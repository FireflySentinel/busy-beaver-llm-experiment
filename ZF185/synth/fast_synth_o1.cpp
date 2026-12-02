#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

struct Trans {
    int8_t w;
    int8_t d;   // -1 (L) or +1 (R)
    int16_t n;
    bool operator==(const Trans& o) const { return w == o.w && d == o.d && n == o.n; }
    bool operator!=(const Trans& o) const { return !(*this == o); }
    bool operator<(const Trans& o) const { return tie(w, d, n) < tie(o.w, o.d, o.n); }
};

struct Case {
    int site_id;
    int exp_kind;  // 0=HALT, 1=EXIT_LEFT, 2=ROOT
    int exp_q;
    uint64_t w0;
    uint64_t w1;
};

struct Spec {
    int N, HALT, root, readSuccess, readZero, protCount;
    int root_h, win_len;
    string guard_str, init_addr;
    vector<string> names;
    vector<array<Trans, 2>> init_tm;
    vector<Case> cases;
};

static uint64_t parse_bits(const string& s) {
    uint64_t v = 0;
    for (size_t i = 0; i < s.size(); ++i)
        if (s[i] == '1') v |= (1ULL << i);
    return v;
}

static Spec load_spec(const string& path) {
    ifstream in(path);
    if (!in) { cerr << "Cannot open " << path << "\n"; exit(1); }
    Spec sp;
    string hdr;
    getline(in, hdr);
    istringstream hs(hdr);
    hs >> sp.N >> sp.HALT >> sp.root >> sp.readSuccess >> sp.readZero >> sp.protCount;
    if (!(hs >> sp.root_h >> sp.win_len >> sp.guard_str >> sp.init_addr)) {
        sp.root_h = 38; sp.win_len = 47;
        sp.guard_str = "01111110"; sp.init_addr = "100000";
    }
    sp.names.resize(sp.N);
    for (int i = 0; i < sp.N; ++i) in >> sp.names[i];
    sp.init_tm.resize(sp.N);
    for (int q = 0; q < sp.N; ++q) {
        for (int b = 0; b < 2; ++b) {
            int w, d, n;
            in >> w >> d >> n;
            sp.init_tm[q][b] = {(int8_t)w, (int8_t)d, (int16_t)n};
        }
    }
    int nc;
    in >> nc;
    sp.cases.resize(nc);
    for (int i = 0; i < nc; ++i) {
        string s0, s1;
        in >> sp.cases[i].site_id >> sp.cases[i].exp_kind >> sp.cases[i].exp_q >> s0 >> s1;
        sp.cases[i].w0 = parse_bits(s0);
        sp.cases[i].w1 = parse_bits(s1);
    }
    return sp;
}

struct Machine {
    int max_states, HALT, root, protCount, root_h, win_len, reg0_slot;
    vector<uint8_t> guard_bits, init_addr_comp;
    vector<array<Trans, 2>> tm;
    vector<uint8_t> alive;
    int num_alive;

    bool run_case(const Case& c, int max_steps = 450) const {
        uint64_t w = c.w0;
        int q = root, h = root_h;
        for (int step = 0; step < max_steps; ++step) {
            if (q == HALT) return c.exp_kind == 0;
            if (h < 0) return c.exp_kind == 1 && q == c.exp_q && w == c.w1;
            if (h >= win_len) return false;
            int b = (w >> h) & 1;
            const Trans& t = tm[q][b];
            if (t.w) w |= (1ULL << h);
            else w &= ~(1ULL << h);
            h += t.d;
            q = t.n;
            if (q == root && h == root_h) return c.exp_kind == 2 && w == c.w1;
        }
        return false;
    }

    void collect_info(const vector<Case>& cases,
                      vector<vector<int>>& visits,
                      vector<vector<int>>& arm_visits,
                      vector<uint64_t>& arm_ctx6_mask) const {
        visits.assign(max_states, {});
        arm_visits.assign(2 * max_states, {});
        arm_ctx6_mask.assign(2 * max_states, 0);
        vector<int> seen_q(max_states, -1);
        vector<int> seen_a(2 * max_states, -1);
        for (int ci = 0; ci < (int)cases.size(); ++ci) {
            uint64_t w = cases[ci].w0;
            int q = root, h = root_h;
            for (int step = 0; step < 450; ++step) {
                if (q == HALT || h < 0 || h >= win_len) break;
                int b = (w >> h) & 1;
                if (seen_q[q] != ci) { seen_q[q] = ci; visits[q].push_back(ci); }
                int a = 2 * q + b;
                if (seen_a[a] != ci) { seen_a[a] = ci; arm_visits[a].push_back(ci); }
                if (h + 6 < win_len) {
                    int ctx = (w >> (h + 1)) & 63;
                    arm_ctx6_mask[a] |= (1ULL << ctx);
                } else {
                    int avail = (win_len - 1) - h;
                    int ctx = (int)((w >> (h + 1)) & ((1ULL << avail) - 1));
                    arm_ctx6_mask[a] |= (1ULL << (ctx & 63));
                }
                const Trans& t = tm[q][b];
                if (t.w) w |= (1ULL << h);
                else w &= ~(1ULL << h);
                h += t.d;
                q = t.n;
                if (q == root && h == root_h) break;
            }
        }
    }

    bool verify_all(const vector<Case>& cases) const {
        for (const auto& c : cases) if (!run_case(c)) return false;
        return true;
    }

    int check_blank_startup(int start_q, int* out_cand = nullptr, int max_steps = 120000, bool prefer_cand2 = true, bool forbid_zero = false) const {
        const int OFF = 512;
        uint8_t tape[1024] = {0};
        int min_p = OFF;
        int q = start_q, h = OFF;
        int gl = (int)guard_bits.size();
        int al = (int)init_addr_comp.size();
        int min_g = root_h + 1;
        int fallback_step = -1, fallback_cand = -1;
        for (int step = 1; step <= max_steps; ++step) {
            if (h < 2 || h >= 1020) break;
            int b = tape[h];
            const Trans& t = tm[q][b];
            tape[h] = t.w;
            if (t.w && h < min_p) min_p = h;
            h += t.d;
            q = t.n;
            if (q == HALT || (forbid_zero && q == 0)) return -1;
            if (q == root && h >= 100 && h <= 1000) {
                bool ok = true;
                for (int k = 0; k < gl; ++k) if (tape[h + 1 + k] != guard_bits[k]) { ok = false; break; }
                if (!ok) continue;
                for (int k = 0; k < al; ++k) if (tape[h - k] != init_addr_comp[k]) { ok = false; break; }
                if (!ok) continue;
                int g = al;
                while (h - g > 30 && tape[h - g] == 1) ++g;
                if (g < min_g || tape[h - g] != 0 || tape[h - g - 1] != 0) continue;
                int p = h - g - 2;
                int cand_val = -1;
                for (int r = 0; r < 9; ++r) {
                    int ones = 0;
                    while (p > 2 && ones < 20 && tape[p] == 1) { ++ones; --p; }
                    if (ones == 0 || ones >= 20 || tape[p] != 0) { ok = false; break; }
                    int val = ones - 1;
                    if (r == reg0_slot) {
                        cand_val = val;
                    } else {
                        if (val != 0) { ok = false; break; }
                    }
                    --p;
                }
                if (!ok || cand_val < 0) continue;
                for (int qpos = min_p; qpos <= p; ++qpos) if (tape[qpos] != 0) { ok = false; break; }
                if (ok) {
                    if (cand_val == 2 || (!prefer_cand2 && cand_val >= 1)) {
                        if (out_cand) *out_cand = cand_val;
                        return step;
                    }
                    if (cand_val >= 1 && fallback_step < 0) {
                        fallback_step = step;
                        fallback_cand = cand_val;
                    }
                    // If cand_val == 0 or 1, keep simulating so it naturally advances to cand_val == 2!
                    if (cand_val >= 3) break;
                }
            }
        }
        if (fallback_step > 0) {
            if (out_cand) *out_cand = fallback_cand;
            return fallback_step;
        }
        return -1;
    }

    struct StartupResult {
        int mode;       // -1=none, 0=start0, 1=direct q (no start0), 2=unused 0-arm (no start0), 3=1-edit 0-arm (no start0)
        int start_q;    // q to map to state 0 (0 for mode=0; chosen q for mode=1,2,3)
        Trans patch_t;  // replacement for tm[start_q][0] when mode is 0, 2, or 3
        int steps;
        int cand;
    };

    StartupResult find_best_startup(const vector<vector<int>>& arm_visits,
                                    const vector<vector<Trans>>* arm_lb = nullptr,
                                    const vector<Case>* cases = nullptr,
                                    const vector<vector<int>>* visits = nullptr) const {
        StartupResult best = {-1, -1, {0, 0, -1}, -1, -1};
        auto better = [&](const StartupResult& a, const StartupResult& b) {
            if (a.mode < 0) return false;
            if (b.mode < 0) return true;
            int eff_a = num_alive - (a.mode >= 1 ? 1 : 0);
            int eff_b = num_alive - (b.mode >= 1 ? 1 : 0);
            if (eff_a != eff_b) return eff_a < eff_b;
            bool c2_a = (a.cand == 2), c2_b = (b.cand == 2);
            if (c2_a != c2_b) return c2_a;
            return a.steps < b.steps;
        };

        bool zero_used = (visits && !(*visits)[0].empty());
        for (int q = 1; q < max_states && !zero_used; ++q) {
            if (!alive[q]) continue;
            if (tm[q][0].n == 0 || tm[q][1].n == 0) zero_used = true;
        }
        if (!zero_used) { // mode 1..3 only if start0 is completely unreferenced by all alive states >= 1!
        for (int q = 1; q < max_states; ++q) {
            if (!alive[q]) continue;
            int cand = -1;
            int st = check_blank_startup(q, &cand, 120000, true, true);
            if (st > 0) {
                StartupResult r = {1, q, tm[q][0], st, cand};
                if (better(r, best)) best = r;
                if (cand == 2) return best;
            }
        }
        // mode 2: unused 0-arm in decoder state q >= mod_min (eliminates start0!)
        int mod_min2 = (protCount >= 39) ? 37 : protCount;
        for (int q = mod_min2; q < max_states; ++q) {
            if (!alive[q] || !arm_visits[2 * q].empty()) continue;
            Machine tmp = *this;
            for (int8_t d0 : {(int8_t)-1, (int8_t)1}) {
                for (int q1 = 1; q1 < max_states; ++q1) {
                    if (!alive[q1] || q1 == q) continue;
                    tmp.tm[q][0] = {1, d0, (int16_t)q1};
                    int cand = -1;
                    int st = tmp.check_blank_startup(q, &cand, 120000, true, true);
                    if (st > 0) {
                        StartupResult r = {2, q, tmp.tm[q][0], st, cand};
                        if (better(r, best)) best = r;
                        if (cand == 2) return best;
                    }
                }
            }
        }
        // mode 3: 1-edit neutral rewrite of a decoder state's 0-arm to w=1 (BOTH d=+1 AND d=-1! Eliminates start0!)
        if (arm_lb && cases && visits) {
            Machine tmp = *this;
            int mod_min = (protCount >= 39) ? 37 : protCount;
            // Precompute ALL valid blank-tape boot transitions (1, L/R, q1) (forbid_zero=true on rest)!
            vector<Trans> valid_boots;
            for (int8_t d0 : {(int8_t)-1, (int8_t)1}) {
                for (int q1 = 1; q1 < max_states; ++q1) {
                    if (!alive[q1]) continue;
                    tmp.tm[0][0] = {1, d0, (int16_t)q1};
                    int cand0 = -1;
                    int st0 = tmp.check_blank_startup(0, &cand0, 120000, true, false);
                    if (st0 > 0) valid_boots.push_back({1, d0, (int16_t)q1});
                }
            }
            tmp.tm[0][0] = tm[0][0];
            for (int q = mod_min; q < max_states; ++q) {
                if (!alive[q] || q == root) continue;
                int a = 2 * q;
                Trans orig = tm[q][0];
                // 3a: right-lookback neutral rewrites (d=+1)
                if (a < (int)arm_lb->size()) {
                    for (const Trans& t : (*arm_lb)[a]) {
                        if (t.w != 1 || t == orig || t.n == q || t.n == 0 || t.n == HALT) continue;
                        tmp.tm[q][0] = t;
                        int cand = -1;
                        int st = tmp.check_blank_startup(q, &cand, 120000, true, true);
                        if (st > 0) {
                            bool ok = true;
                            for (int ci : (*visits)[q]) if (!tmp.run_case((*cases)[ci])) { ok = false; break; }
                            if (ok) {
                                StartupResult r = {3, q, t, st, cand};
                                if (better(r, best)) best = r;
                                if (cand == 2) { tmp.tm[q][0] = orig; return best; }
                            }
                        }
                    }
                }
                // 3b: test ALL valid (1, L/R, q1) boot transitions directly on low-visit 0-arms (<= 10 visits, including jump/halt sites!)
                if (arm_visits[a].size() <= 10) {
                    for (const Trans& t : valid_boots) {
                        if (t == orig || t.n == q || t.n == 0 || t.n == HALT) continue;
                        tmp.tm[q][0] = t;
                        bool ok = true;
                        for (int ci : arm_visits[a]) if (!tmp.run_case((*cases)[ci])) { ok = false; break; }
                        if (!ok) continue;
                        int cand = -1;
                        int st = tmp.check_blank_startup(q, &cand, 120000, true, true);
                        if (st > 0) {
                            StartupResult r = {3, q, t, st, cand};
                            if (better(r, best)) best = r;
                            if (cand == 2) { tmp.tm[q][0] = orig; return best; }
                        }
                    }
                }
                tmp.tm[q][0] = orig;
            }
        }
        } // end if (!zero_used)
        if (best.mode >= 1) return best;

        // mode 0: dedicated start0 (test BOTH 1L and 1R!)
        if (alive[0]) {
            int cand = -1;
            int st = check_blank_startup(0, &cand);
            if (st > 0) {
                StartupResult r = {0, 0, tm[0][0], st, cand};
                if (better(r, best)) best = r;
                if (cand == 2) return best;
            }
            Machine tmp = *this;
            for (int8_t d0 : {(int8_t)-1, (int8_t)1}) {
                for (int q1 = 1; q1 < max_states; ++q1) {
                    if (!alive[q1]) continue;
                    tmp.tm[0][0] = {1, d0, (int16_t)q1};
                    int cand2 = -1;
                    int st2 = tmp.check_blank_startup(0, &cand2);
                    if (st2 > 0) {
                        StartupResult r = {0, 0, tmp.tm[0][0], st2, cand2};
                        if (better(r, best)) best = r;
                        if (cand2 == 2) return best;
                    }
                }
            }
        }
        return best;
    }

    string export_tm(const StartupResult& sr) const {
        vector<int> ids;
        if (sr.mode >= 1) {
            ids.push_back(sr.start_q);
            for (int q = 1; q < max_states; ++q)
                if (alive[q] && q != sr.start_q) ids.push_back(q);
        } else {
            ids.push_back(0);
            for (int q = 1; q < max_states; ++q)
                if (alive[q]) ids.push_back(q);
        }
        vector<int> remap(max_states + 1, -1);
        for (int i = 0; i < (int)ids.size(); ++i) remap[ids[i]] = i;
        int new_halt = (int)ids.size();
        remap[HALT] = new_halt;

        ostringstream out;
        for (int i = 0; i < (int)ids.size(); ++i) {
            int q = ids[i];
            for (int b = 0; b < 2; ++b) {
                Trans t = tm[q][b];
                if ((sr.mode == 0 || sr.mode == 2 || sr.mode == 3) && q == sr.start_q && b == 0 && sr.patch_t.n >= 0)
                    t = sr.patch_t;
                int dst = remap[t.n];
                if (dst < 0) { cerr << "FATAL REMAP BUG q=" << q << " b=" << b << " t.n=" << t.n << "\n"; exit(99); }
                out << i << " " << b << " " << (int)t.w << " " << (t.d < 0 ? 'L' : 'R') << " " << dst << "\n";
            }
        }
        return out.str();
    }
};

struct LocalRes {
    int16_t q;
    uint8_t tape7;
    bool valid;
    bool operator==(const LocalRes& o) const { return valid == o.valid && q == o.q && tape7 == o.tape7; }
};

static inline LocalRes sim_local_right6(const Machine& M, int p, int wr, int ctx6, int max_steps = 28) {
    uint8_t t = (uint8_t)(wr | (ctx6 << 1));
    int q = p, h = 1;
    for (int st = 0; st < max_steps; ++st) {
        if (q == M.HALT) return {(int16_t)M.HALT, 0, true};
        if (h == -1) return {(int16_t)q, t, true};
        if (h < -1 || h >= 7) return {-1, 0, false};
        int b = (t >> h) & 1;
        const Trans& tr = M.tm[q][b];
        if (tr.w) t |= (1u << h); else t &= ~(1u << h);
        h += tr.d; q = tr.n;
    }
    return {-1, 0, false};
}

static inline LocalRes sim_local_arm6(const Machine& M, int u, int b, int ctx6, int max_steps = 28) {
    uint8_t t = (uint8_t)(b | (ctx6 << 1));
    int q = u, h = 0;
    for (int st = 0; st < max_steps; ++st) {
        if (q == M.HALT) return {(int16_t)M.HALT, 0, true};
        if (h == -1) return {(int16_t)q, t, true};
        if (h < -1 || h >= 7) return {-1, 0, false};
        int bit = (t >> h) & 1;
        const Trans& tr = M.tm[q][bit];
        if (tr.w) t |= (1u << h); else t &= ~(1u << h);
        h += tr.d; q = tr.n;
    }
    return {-1, 0, false};
}

static bool test_merge(Machine& M, const vector<Case>& cases,
                       const vector<vector<int>>& visits,
                       int u, int v, Trans o0, Trans o1) {
    vector<pair<int, Trans>> saved;
    for (int q = 0; q < M.max_states; ++q) {
        if (!M.alive[q] || q == v) continue;
        for (int b = 0; b < 2; ++b) {
            if (M.tm[q][b].n == v) {
                saved.push_back({2 * q + b, M.tm[q][b]});
                M.tm[q][b].n = (int16_t)u;
            }
        }
    }
    Trans old0 = M.tm[u][0], old1 = M.tm[u][1];
    if (o0.n == v) o0.n = (int16_t)u;
    if (o1.n == v) o1.n = (int16_t)u;
    M.tm[u][0] = o0; M.tm[u][1] = o1;

    bool ok = true;
    for (int ci : visits[u]) if (!M.run_case(cases[ci])) { ok = false; break; }
    if (ok) for (int ci : visits[v]) if (!M.run_case(cases[ci])) { ok = false; break; }

    M.tm[u][0] = old0; M.tm[u][1] = old1;
    for (auto& kv : saved) M.tm[kv.first >> 1][kv.first & 1] = kv.second;
    return ok;
}

static void commit_merge(Machine& M, int u, int v, Trans o0, Trans o1) {
    for (int q = 0; q < M.max_states; ++q) {
        if (!M.alive[q] || q == v) continue;
        for (int b = 0; b < 2; ++b)
            if (M.tm[q][b].n == v) M.tm[q][b].n = (int16_t)u;
    }
    if (o0.n == v) o0.n = (int16_t)u;
    if (o1.n == v) o1.n = (int16_t)u;
    M.tm[u][0] = o0; M.tm[u][1] = o1;
    M.alive[v] = 0; M.num_alive--;
}

struct Analysis {
    vector<int> alive_all, mod_list;
    vector<LocalRes> eff;
    vector<array<LocalRes, 64>> want;
    vector<uint8_t> want_ok;
    vector<vector<Trans>> arm_lb;
};

static Analysis analyze_machine(const Machine& M, const vector<uint64_t>& arm_ctx6_mask) {
    Analysis A;
    int mod_min = (M.protCount >= 39) ? 37 : M.protCount;
    for (int q = 0; q < M.max_states; ++q) {
        if (!M.alive[q]) continue;
        A.alive_all.push_back(q);
        if (q >= mod_min && q != M.root) A.mod_list.push_back(q);
    }
    int cap = M.max_states;
    uint64_t used_ctx_union = 0;
    for (int u : A.mod_list) used_ctx_union |= arm_ctx6_mask[2*u] | arm_ctx6_mask[2*u+1];
    vector<int> active_ctxs;
    for (int c = 0; c < 64; ++c) if (used_ctx_union & (1ULL << c)) active_ctxs.push_back(c);

    A.eff.resize(cap * 2 * 64);
    for (int p : A.alive_all)
        for (int wr = 0; wr < 2; ++wr)
            for (int c : active_ctxs)
                A.eff[(p * 2 + wr) * 64 + c] = sim_local_right6(M, p, wr, c);

    A.want.resize(2 * cap);
    A.want_ok.assign(2 * cap, 0);
    for (int u : A.mod_list) {
        for (int b = 0; b < 2; ++b) {
            int a = 2 * u + b;
            bool ok = true;
            for (uint64_t m = arm_ctx6_mask[a]; m; m &= m - 1) {
                int c = __builtin_ctzll(m);
                A.want[a][c] = sim_local_arm6(M, u, b, c);
                if (!A.want[a][c].valid) { ok = false; break; }
            }
            A.want_ok[a] = ok ? 1 : 0;
        }
    }

    A.arm_lb.resize(2 * cap);
    for (int u : A.mod_list) {
        for (int b = 0; b < 2; ++b) {
            int a = 2 * u + b;
            uint64_t mask = arm_ctx6_mask[a];
            if (!mask || !A.want_ok[a]) continue;
            for (int p : A.alive_all) {
                if (p == u) continue;
                for (int wr = 0; wr < 2; ++wr) {
                    bool ok = true;
                    for (uint64_t m = mask; m; m &= m - 1) {
                        int c = __builtin_ctzll(m);
                        if (!(A.eff[(p * 2 + wr) * 64 + c] == A.want[a][c])) { ok = false; break; }
                    }
                    if (ok) A.arm_lb[a].push_back({(int8_t)wr, 1, (int16_t)p});
                }
            }
            sort(A.arm_lb[a].begin(), A.arm_lb[a].end());
        }
    }
    return A;
}

static vector<Machine> detect_mutual_bounce_seeds(const Machine& base, const vector<Case>& cases) {
    vector<Machine> seeds;
    seeds.push_back(base);

    vector<vector<int>> visits, arm_visits;
    vector<uint64_t> arm_ctx6_mask;
    base.collect_info(cases, visits, arm_visits, arm_ctx6_mask);
    Analysis A = analyze_machine(base, arm_ctx6_mask);

    for (int u : A.mod_list) {
        for (int b = 0; b < 2; ++b) {
            int au = 2 * u + b;
            if (!A.want_ok[au] || arm_ctx6_mask[au] == 0) continue;
            for (const Trans& t : A.arm_lb[au]) {
                if (t.w != b || t.d != 1) continue;
                int v = t.n;
                int mod_min_mb = (base.protCount >= 39) ? 37 : base.protCount;
                if (v < mod_min_mb || v == base.root || v == u) continue;
                int av = 2 * v + b;
                if (!A.want_ok[av] || arm_ctx6_mask[av] == 0) continue;
                Machine M2 = base;
                M2.tm[u][b] = {(int8_t)b, 1, (int16_t)v};
                M2.tm[v][b] = {(int8_t)b, 1, (int16_t)u};
                bool ok = true;
                for (int ci : arm_visits[au]) if (!M2.run_case(cases[ci])) { ok = false; break; }
                if (ok) for (int ci : arm_visits[av]) if (!M2.run_case(cases[ci])) { ok = false; break; }
                if (ok && M2.verify_all(cases)) {
                    vector<int> feeders;
                    for (int p : A.mod_list) {
                        if (p == u || p == v) continue;
                        if (M2.tm[p][b].n == u || M2.tm[p][b].n == v) feeders.push_back(p);
                    }
                    M2.collect_info(cases, visits, arm_visits, arm_ctx6_mask);
                    for (int w : A.mod_list) {
                        if (w == u || w == v) continue;
                        int aw = 2 * w + b;
                        if (!A.want_ok[aw] || arm_ctx6_mask[aw] == 0 || M2.tm[w][b].d == 1) continue;
                        for (int p : feeders) {
                            if (p == w) continue;
                            bool lok = true;
                            for (uint64_t m = arm_ctx6_mask[aw]; m; m &= m - 1) {
                                int c = __builtin_ctzll(m);
                                if (!(sim_local_right6(M2, p, b, c) == A.want[aw][c])) { lok = false; break; }
                            }
                            if (lok) {
                                Machine M3 = M2;
                                M3.tm[w][b] = {(int8_t)b, 1, (int16_t)p};
                                bool gok = true;
                                for (int ci : arm_visits[aw]) if (!M3.run_case(cases[ci])) { gok = false; break; }
                                if (gok) seeds.push_back(M3);
                            }
                        }
                    }
                    seeds.push_back(M2);
                }
            }
        }
    }
    return seeds;
}

struct MergeCand { int u, v; Trans o0, o1; int score; };

static vector<MergeCand> find_merges(
    Machine& M, const vector<Case>& cases,
    const vector<vector<int>>& visits,
    const vector<uint64_t>& arm_ctx6_mask,
    const Analysis& A) {
    vector<MergeCand> result;
    for (size_t i = 0; i < A.mod_list.size(); ++i) {
        int u = A.mod_list[i];
        for (size_t j = i + 1; j < A.mod_list.size(); ++j) {
            int v = A.mod_list[j];
            vector<Trans> opts[2];
            bool possible = true;
            for (int b = 0; b < 2; ++b) {
                int au = 2 * u + b, av = 2 * v + b;
                uint64_t mu = arm_ctx6_mask[au], mv = arm_ctx6_mask[av];
                if (mu == 0 && mv == 0) opts[b].push_back(M.tm[u][b]);
                else if (mu == 0) opts[b].push_back(M.tm[v][b]);
                else if (mv == 0) opts[b].push_back(M.tm[u][b]);
                else if (M.tm[u][b] == M.tm[v][b]) opts[b].push_back(M.tm[u][b]);
                else {
                    if (A.want_ok[au] && A.want_ok[av]) {
                        const auto& lu = A.arm_lb[au]; const auto& lv = A.arm_lb[av];
                        size_t p1 = 0, p2 = 0;
                        while (p1 < lu.size() && p2 < lv.size()) {
                            if (lu[p1] == lv[p2]) {
                                int tp = lu[p1].n;
                                if (tp != u && tp != v)
                                    opts[b].push_back(lu[p1]);
                                ++p1; ++p2;
                            } else if (lu[p1] < lv[p2]) ++p1; else ++p2;
                        }
                    }
                    if (opts[b].empty()) {
                        if (M.tm[u][b].d == 1) opts[b].push_back(M.tm[u][b]);
                        if (M.tm[v][b].d == 1) opts[b].push_back(M.tm[v][b]);
                    }
                    if (M.tm[u][b].w == M.tm[v][b].w && M.tm[u][b].d == M.tm[v][b].d &&
                        ((M.tm[u][b].n == u || M.tm[u][b].n == v) && (M.tm[v][b].n == u || M.tm[v][b].n == v))) {
                        opts[b].push_back({M.tm[u][b].w, M.tm[u][b].d, (int16_t)u});
                    }
                    if (opts[b].empty()) { possible = false; break; }
                }
            }
            if (!possible) continue;
            if (opts[0].size() > 8) opts[0].resize(8);
            if (opts[1].size() > 8) opts[1].resize(8);
            for (const Trans& o0 : opts[0]) {
                bool got = false;
                for (const Trans& o1 : opts[1]) {
                    if (test_merge(M, cases, visits, u, v, o0, o1)) {
                        int sc = (o0 == M.tm[u][0] || o0 == M.tm[v][0]) + (o1 == M.tm[u][1] || o1 == M.tm[v][1]);
                        result.push_back({u, v, o0, o1, sc});
                        got = true; break;
                    }
                }
                if (got) break;
            }
        }
    }
    return result;
}

// ============================================================================
// EXHAUSTIVE 1-EDIT POLISH ON STUCK LOW-STATE MACHINES!
// Checks EVERY neutral single-arm rewrite (including rewriting an arm into
// chainI/chainD or any DAG state!) to see if it unlocks a new merge!
// ============================================================================
static bool try_1edit_unlock_merge(
    Machine& M, const vector<Case>& cases,
    const vector<vector<int>>& visits,
    const vector<vector<int>>& arm_visits,
    const vector<uint64_t>& arm_ctx6_mask,
    const Analysis& A) {
    // Collect all single-arm neutral rewrites u_ed/b_ed -> cand (different from orig!)
    // Focus on candidate arms that are modifiable and have a neutral right-lookback in A.arm_lb!
    // Check if applying ONE neutral rewrite unlocks ANY merge (u, v) whose other arm matches and b-arm ctxs are disjoint!
    struct DisjPair { int u, v, b; Trans other_t; };
    vector<DisjPair> dpairs;
    for (size_t i = 0; i < A.mod_list.size(); ++i) {
        int u = A.mod_list[i];
        for (size_t j = i + 1; j < A.mod_list.size(); ++j) {
            int v = A.mod_list[j];
            for (int b = 0; b < 2; ++b) {
                int ob = 1 - b;
                int au = 2*u+b, av = 2*v+b;
                uint64_t mu = arm_ctx6_mask[au], mv = arm_ctx6_mask[av];
                if (!mu || !mv || (mu & mv) != 0) continue;
                if (!A.want_ok[au] || !A.want_ok[av]) continue;
                if (M.tm[u][b] == M.tm[v][b]) continue;
                int au_o = 2*u+ob, av_o = 2*v+ob;
                Trans ot; bool ok = false;
                if (M.tm[u][ob] == M.tm[v][ob]) { ot = M.tm[u][ob]; ok = true; }
                else if (arm_ctx6_mask[au_o] == 0) { ot = M.tm[v][ob]; ok = true; }
                else if (arm_ctx6_mask[av_o] == 0) { ot = M.tm[u][ob]; ok = true; }
                else if (A.want_ok[au_o] && A.want_ok[av_o]) {
                    const auto& lu = A.arm_lb[au_o]; const auto& lv = A.arm_lb[av_o];
                    size_t p1 = 0, p2 = 0;
                    while (p1 < lu.size() && p2 < lv.size()) {
                        if (lu[p1] == lv[p2]) {
                            if (lu[p1].n != u && lu[p1].n != v) { ot = lu[p1]; ok = true; break; }
                            ++p1; ++p2;
                        } else if (lu[p1] < lv[p2]) ++p1; else ++p2;
                    }
                }
                if (ok) dpairs.push_back({u, v, b, ot});
            }
        }
    }
    if (dpairs.empty()) return false;

    // For EVERY modifiable state q_ed and bit b_ed, try EVERY valid neutral right-rewrite nt in A.arm_lb[2*q_ed+b_ed]!
    // When q_ed/b_ed is set to nt, test if q_ed (or ANY parent p pointing to q_ed!) now merges any pair in dpairs!
    for (int q_ed : A.mod_list) {
        for (int b_ed = 0; b_ed < 2; ++b_ed) {
            int a_ed = 2 * q_ed + b_ed;
            if (!A.want_ok[a_ed] || A.arm_lb[a_ed].empty()) continue;
            Trans orig = M.tm[q_ed][b_ed];
            // Also find direct parents of q_ed (plus q_ed itself) as candidate lookback entries!
            vector<int> check_p = {q_ed};
            for (int p : A.alive_all)
                if (p != q_ed && (M.tm[p][0].n == q_ed || M.tm[p][1].n == q_ed)) check_p.push_back(p);

            for (const Trans& nt : A.arm_lb[a_ed]) {
                if (nt == orig) continue;
                M.tm[q_ed][b_ed] = nt;
                // Check if ANY p in check_p now merges ANY pair in dpairs!
                for (const auto& dp : dpairs) {
                    int u = dp.u, v = dp.v, b = dp.b;
                    if (u == q_ed || v == q_ed) continue;
                    int au = 2*u+b, av = 2*v+b;
                    for (int p : check_p) {
                        if (p == u || p == v) continue;
                        for (int wr = 0; wr < 2; ++wr) {
                            bool lok = true;
                            for (uint64_t m = arm_ctx6_mask[au]; m; m &= m - 1) {
                                int c = __builtin_ctzll(m);
                                if (!(sim_local_right6(M, p, wr, c) == A.want[au][c])) { lok = false; break; }
                            }
                            if (!lok) continue;
                            for (uint64_t m = arm_ctx6_mask[av]; m; m &= m - 1) {
                                int c = __builtin_ctzll(m);
                                if (!(sim_local_right6(M, p, wr, c) == A.want[av][c])) { lok = false; break; }
                            }
                            if (!lok) continue;
                            // Local match! Verify globally (neutral rewrite + merge)!
                            bool gok = true;
                            for (int ci : arm_visits[a_ed]) if (!M.run_case(cases[ci])) { gok = false; break; }
                            if (!gok) continue;
                            Trans o0 = (b == 0) ? Trans{(int8_t)wr, 1, (int16_t)p} : dp.other_t;
                            Trans o1 = (b == 1) ? Trans{(int8_t)wr, 1, (int16_t)p} : dp.other_t;
                            if (test_merge(M, cases, visits, u, v, o0, o1)) {
                                Machine M2 = M;
                                commit_merge(M2, u, v, o0, o1);
                                if (M2.verify_all(cases)) {
                                    M = std::move(M2);
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            M.tm[q_ed][b_ed] = orig;
        }
    }
    return false;
}

// ============================================================================
// NEW IN v11: INCOMING-EDGE SPLITTING / STATE DISSOLUTION!
// For any modifiable state v with <= 4 incoming edges, independently redirect
// EVERY incoming arm (p, b) -> v to a neutral replacement NOT targeting v!
// ============================================================================
static bool try_dissolve_state(
    Machine& M, const vector<Case>& cases,
    const vector<vector<int>>& visits,
    const vector<uint64_t>& arm_ctx6_mask,
    const Analysis& A) {
    int mod_min = (M.protCount >= 39) ? 37 : M.protCount;
    for (int v : A.mod_list) {
        if (v == M.root) continue;
        vector<pair<int, int>> in_edges;
        bool blocked = false;
        for (int p = 0; p < M.max_states; ++p) {
            if (!M.alive[p] || p == v) continue;
            for (int b = 0; b < 2; ++b) {
                if (M.tm[p][b].n == v) {
                    if (p < mod_min || p == M.root) { blocked = true; break; }
                    in_edges.push_back({p, b});
                }
            }
            if (blocked) break;
        }
        if (blocked || in_edges.empty() || in_edges.size() > 4) continue;

        vector<Trans> repls;
        bool all_ok = true;
        for (auto [p, b] : in_edges) {
            int ap = 2 * p + b;
            Trans chosen = {-1, 0, -1};
            if (arm_ctx6_mask[ap] == 0) {
                chosen = {0, 1, (int16_t)M.root};
            } else if (A.want_ok[ap]) {
                for (const Trans& t : A.arm_lb[ap]) {
                    if (t.n != v && t.n != 0 && t != M.tm[p][b]) {
                        chosen = t; break;
                    }
                }
            }
            if (chosen.n < 0) { all_ok = false; break; }
            repls.push_back(chosen);
        }
        if (!all_ok) continue;

        Machine M2 = M;
        for (size_t i = 0; i < in_edges.size(); ++i) {
            auto [p, b] = in_edges[i];
            M2.tm[p][b] = repls[i];
        }
        M2.alive[v] = 0; M2.num_alive--;
        if (M2.verify_all(cases)) {
            M = std::move(M2);
            return true;
        }
    }
    return false;
}

static bool ensure_boot0(Machine& M) {
    int cand = -1;
    if (M.check_blank_startup(0, &cand) > 0 && cand == 2) return true;
    Trans orig = M.tm[0][0];
    Trans best_t = orig;
    int best_c = (M.check_blank_startup(0, &cand) > 0) ? cand : -1;
    for (int8_t d0 : {(int8_t)-1, (int8_t)1}) {
        for (int q1 = 1; q1 < M.max_states; ++q1) {
            if (!M.alive[q1]) continue;
            M.tm[0][0] = {1, d0, (int16_t)q1};
            int c2 = -1;
            if (M.check_blank_startup(0, &c2) > 0) {
                if (c2 == 2) return true;
                if (best_c < 0) { best_c = c2; best_t = M.tm[0][0]; }
            }
        }
    }
    M.tm[0][0] = best_t;
    return best_c >= 1;
}

// ============================================================================
// NEW IN v13: PARTIAL DISSOLVE + MERGE AND EMPTY-0-ARM INTO (0, 1)!!
// 1. Collect which parent arms (p, pb) ever land on (v, b) across cases!
// 2. try_empty_0arm_into_0: redirect ONLY parent arms landing on (v, 0) via A.arm_lb,
//    then absorb v directly into state 0's free 1-arm (0, 1)!
// 3. try_partial_dissolve_merge: for pair (u, v) sharing arm ob, redirect ONLY
//    parent arms landing on (v, b) (when <= 3 visits), then merge (u, v)!
// ============================================================================
static bool try_partial_dissolve_and_free01(
    Machine& M, const vector<Case>& cases,
    const vector<vector<int>>& visits,
    const vector<vector<int>>& arm_visits,
    const vector<uint64_t>& arm_ctx6_mask,
    const Analysis& A) {
    int mod_min = (M.protCount >= 39) ? 37 : M.protCount;
    // Collect parent arms landing on each (v, b) when arm_visits[2*v+b].size() <= 4!
    vector<vector<pair<int,int>>> arm_parents(2 * M.max_states);
    vector<uint8_t> interesting(2 * M.max_states, 0);
    for (int v : A.mod_list) {
        for (int b = 0; b < 2; ++b) {
            int sz = (int)arm_visits[2*v+b].size();
            if (sz >= 1 && sz <= 4) interesting[2*v+b] = 1;
        }
    }
    for (int v : A.mod_list) {
        for (int b = 0; b < 2; ++b) {
            int av = 2*v+b;
            if (!interesting[av]) continue;
            set<pair<int,int>> pset;
            for (int ci : arm_visits[av]) {
                uint64_t w = cases[ci].w0;
                int q = M.root, h = M.root_h;
                int prev_q = -1, prev_b = -1;
                for (int step = 0; step < 450; ++step) {
                    if (q == M.HALT || h < 0 || h >= M.win_len) break;
                    int bit = (w >> h) & 1;
                    if (q == v && bit == b && prev_q >= 0) pset.insert({prev_q, prev_b});
                    const Trans& t = M.tm[q][bit];
                    prev_q = q; prev_b = bit;
                    if (t.w) w |= (1ULL << h); else w &= ~(1ULL << h);
                    h += t.d; q = t.n;
                    if (q == M.root && h == M.root_h) break;
                }
            }
            arm_parents[av].assign(pset.begin(), pset.end());
        }
    }

    // 1) try_empty_0arm_into_0 when state 0 is completely unreferenced!
    bool zero_free = M.alive[0];
    for (int q = 1; q < M.max_states && zero_free; ++q)
        if (M.alive[q] && (M.tm[q][0].n == 0 || M.tm[q][1].n == 0)) zero_free = false;
    if (zero_free) {
        for (int v : A.mod_list) {
            int av0 = 2 * v;
            if (!interesting[av0] || arm_parents[av0].empty() || arm_parents[av0].size() > 2) continue;
            // Check every parent arm (p, pb) landing on (v, 0) is modifiable and has a neutral replacement NOT targeting v or 0!
            vector<vector<Trans>> p_opts;
            bool ok_p = true;
            for (auto [p, pb] : arm_parents[av0]) {
                if (p < mod_min || p == M.root || p == v) { ok_p = false; break; }
                int ap = 2 * p + pb;
                vector<Trans> opts;
                if (A.want_ok[ap]) {
                    for (const Trans& t : A.arm_lb[ap])
                        if (t.n != v && t.n != 0 && t != M.tm[p][pb]) opts.push_back(t);
                }
                if (opts.empty()) { ok_p = false; break; }
                if (opts.size() > 6) opts.resize(6);
                p_opts.push_back(opts);
            }
            if (!ok_p) continue;
            // Try combinations (at most 6 or 36)!
            size_t n1 = p_opts[0].size(), n2 = (p_opts.size() == 2) ? p_opts[1].size() : 1;
            for (size_t i1 = 0; i1 < n1; ++i1) {
                for (size_t i2 = 0; i2 < n2; ++i2) {
                    Machine M2 = M;
                    auto [p0, pb0] = arm_parents[av0][0];
                    M2.tm[p0][pb0] = p_opts[0][i1];
                    if (p_opts.size() == 2) {
                        auto [p1, pb1] = arm_parents[av0][1];
                        M2.tm[p1][pb1] = p_opts[1][i2];
                    }
                    // Redirect remaining edges pointing to v -> 0, set tm[0][1] = tm[v][1]!
                    M2.tm[0][1] = M2.tm[v][1];
                    if (M2.tm[0][1].n == v) M2.tm[0][1].n = 0;
                    for (int q = 1; q < M2.max_states; ++q) {
                        if (!M2.alive[q] || q == v) continue;
                        for (int b = 0; b < 2; ++b)
                            if (M2.tm[q][b].n == v) M2.tm[q][b].n = 0;
                    }
                    M2.alive[v] = 0; M2.num_alive--;
                    bool lok = true;
                    for (int ci : visits[v]) if (!M2.run_case(cases[ci])) { lok = false; break; }
                    if (lok && M2.verify_all(cases) && ensure_boot0(M2)) {
                        M = std::move(M2);
                        return true;
                    }
                }
            }
        }
    }

    // 2) try_partial_dissolve_merge: for any v with low-visit arm (v, b) (1..3 visits, 1 parent),
    //    redirect that parent via A.arm_lb AND merge v with any u matching on arm (1-b)!
    for (int v : A.mod_list) {
        for (int b = 0; b < 2; ++b) {
            int av = 2 * v + b;
            if (!interesting[av] || arm_parents[av].size() != 1) continue;
            auto [p, pb] = arm_parents[av][0];
            if (p < mod_min || p == M.root || p == v) continue;
            int ap = 2 * p + pb;
            if (!A.want_ok[ap] || A.arm_lb[ap].empty()) continue;
            int ob = 1 - b;
            for (int u : A.mod_list) {
                if (u == v || u == p) continue;
                if (M.tm[u][ob] != M.tm[v][ob]) continue;
                for (const Trans& repl : A.arm_lb[ap]) {
                    if (repl.n == v || repl.n == 0 || repl == M.tm[p][pb]) continue;
                    Machine M2 = M;
                    M2.tm[p][pb] = repl;
                    Trans o0 = M2.tm[u][0], o1 = M2.tm[u][1];
                    commit_merge(M2, u, v, o0, o1);
                    bool lok = true;
                    for (int ci : visits[v]) if (!M2.run_case(cases[ci])) { lok = false; break; }
                    if (lok) for (int ci : visits[u]) if (!M2.run_case(cases[ci])) { lok = false; break; }
                    if (lok && M2.verify_all(cases)) {
                        M = std::move(M2);
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

// ============================================================================
// UPGRADED IN v13: PA184-STYLE FREE (0, 1) HALF-STATE BRIDGE!
// ============================================================================
static bool try_free01_bridge(
    Machine& M, const vector<Case>& cases,
    const vector<vector<int>>& arm_visits,
    const vector<uint64_t>& arm_ctx6_mask,
    const Analysis& A,
    mt19937& rng) {
    if (!M.alive[0]) return false;
    // Only use (0, 1) if state 0 is currently completely unreferenced by all alive states >= 1!
    for (int q = 1; q < M.max_states; ++q)
        if (M.alive[q] && (M.tm[q][0].n == 0 || M.tm[q][1].n == 0)) return false;

    // 1) Direct absorption: if ANY modifiable state v has UNUSED 0-arm (arm_visits[2*v].empty()),
    //    redirect all incoming edges of v to state 0 and set tm[0][1] = tm[v][1]!
    for (int v : A.mod_list) {
        if (!arm_visits[2 * v].empty() || arm_visits[2 * v + 1].empty()) continue;
        Machine M2 = M;
        M2.tm[0][1] = M.tm[v][1];
        if (M2.tm[0][1].n == v) M2.tm[0][1].n = 0;
        for (int q = 1; q < M2.max_states; ++q) {
            if (!M2.alive[q] || q == v) continue;
            for (int b = 0; b < 2; ++b)
                if (M2.tm[q][b].n == v) M2.tm[q][b].n = 0;
        }
        M2.alive[v] = 0; M2.num_alive--;
        if (M2.verify_all(cases) && ensure_boot0(M2)) {
            M = std::move(M2);
            return true;
        }
    }

    // 2) PA184-style 2-for-1 helper merge where state 0 supplies a missing 1-arm target (0, 1)!
    int h = -1;
    int mod_min = (M.protCount >= 39) ? 37 : M.protCount;
    for (int q = mod_min; q < M.max_states; ++q) if (!M.alive[q]) { h = q; break; }
    if (h < 0) return false;

    auto prev1_mask = [](uint64_t m) -> int {
        int pm = 0;
        for (; m; m &= m - 1) pm |= (1 << (__builtin_ctzll(m) & 1));
        return pm;
    };
    auto helper_trans_works = [&](const Machine& Mx, Trans ht, int wr, int a) -> bool {
        for (uint64_t m = arm_ctx6_mask[a]; m; m &= m - 1) {
            int c = __builtin_ctzll(m);
            uint8_t t = (uint8_t)(wr | (c << 1));
            int pos = 1;
            if (ht.w) t |= (1u << pos); else t &= ~(1u << pos);
            pos += ht.d; int q = ht.n;
            LocalRes res = {-1, 0, false};
            for (int st = 0; st < 24; ++st) {
                if (q == Mx.HALT) { res = {(int16_t)Mx.HALT, 0, true}; break; }
                if (pos == -1) { res = {(int16_t)q, t, true}; break; }
                if (pos < -1 || pos >= 7) break;
                int bit = (t >> pos) & 1;
                const Trans& tr = Mx.tm[q][bit];
                if (tr.w) t |= (1u << pos); else t &= ~(1u << pos);
                pos += tr.d; q = tr.n;
            }
            if (!res.valid || !(res == A.want[a][c])) return false;
        }
        return true;
    };
    map<tuple<int, int, int>, vector<Trans>> single_ht;
    auto get_ht = [&](int a, int x, int wr) -> const vector<Trans>& {
        auto key = make_tuple(a, x, wr);
        auto it = single_ht.find(key);
        if (it != single_ht.end()) return it->second;
        vector<Trans> v;
        int u = a >> 1;
        for (int s : A.alive_all) {
            if (s == u || s == 0) continue;
            for (int8_t dir : {(int8_t)-1, (int8_t)1}) {
                Trans ht = {(int8_t)x, dir, (int16_t)s};
                if (helper_trans_works(M, ht, wr, a)) v.push_back(ht);
            }
        }
        sort(v.begin(), v.end());
        return single_ht[key] = std::move(v);
    };

    struct DPair { int u, v, b; Trans other_arm; int a0, a1; Trans t0, t1; };
    vector<DPair> dpairs;
    for (size_t i = 0; i < A.mod_list.size(); ++i) {
        int u = A.mod_list[i];
        for (size_t j = i + 1; j < A.mod_list.size(); ++j) {
            int v = A.mod_list[j];
            for (int b = 0; b < 2; ++b) {
                int ob = 1 - b;
                Trans other_t; bool ob_ok = false;
                int au_o = 2*u+ob, av_o = 2*v+ob;
                if (M.tm[u][ob] == M.tm[v][ob]) { other_t = M.tm[u][ob]; ob_ok = true; }
                else if (arm_ctx6_mask[au_o] == 0) { other_t = M.tm[v][ob]; ob_ok = true; }
                else if (arm_ctx6_mask[av_o] == 0) { other_t = M.tm[u][ob]; ob_ok = true; }
                if (!ob_ok) continue;
                int au = 2*u+b, av = 2*v+b;
                if (!A.want_ok[au] || !A.want_ok[av]) continue;
                int pmu = prev1_mask(arm_ctx6_mask[au]), pmv = prev1_mask(arm_ctx6_mask[av]);
                if (!((pmu == 1 && pmv == 2) || (pmu == 2 && pmv == 1))) continue;
                int a0 = (pmu == 1) ? au : av;
                int a1 = (pmu == 2) ? au : av;
                Trans t0 = M.tm[a0>>1][a0&1], t1 = M.tm[a1>>1][a1&1];
                if (t0.d == -1 || t1.d == -1)
                    dpairs.push_back({u, v, b, other_t, a0, a1, t0, t1});
            }
        }
    }
    if (dpairs.size() < 2) return false;
    shuffle(dpairs.begin(), dpairs.end(), rng);
    for (size_t i = 0; i < dpairs.size() && i < 80; ++i) {
        const auto& N1 = dpairs[i];
        for (size_t j = i + 1; j < dpairs.size() && j < 80; ++j) {
            const auto& N2 = dpairs[j];
            if (N1.u == N2.u || N1.u == N2.v || N1.v == N2.u || N1.v == N2.v) continue;
            auto bad_dst = [&](int dst) { return dst == N1.v || dst == N2.v || dst == N1.u || dst == N2.u || dst == 0; };
            for (int side = 0; side < 2; ++side) {
                Trans shared_t = (side == 0) ? N1.t0 : N1.t1;
                Trans shared_t2 = (side == 0) ? N2.t0 : N2.t1;
                if (shared_t.d != -1 || shared_t != shared_t2 || bad_dst(shared_t.n)) continue;
                // Use FULL multi-step get_ht for the other side (1-side) with wr=1!
                const auto& H1 = get_ht(side == 0 ? N1.a1 : N1.a0, 1 - side, 1);
                if (H1.empty()) continue;
                const auto& H2 = get_ht(side == 0 ? N2.a1 : N2.a0, 1 - side, 1);
                if (H2.empty()) continue;
                Trans good_other = {-1, 0, -1};
                for (const Trans& x : H1) {
                    if (bad_dst(x.n)) continue;
                    if (binary_search(H2.begin(), H2.end(), x)) { good_other = x; break; }
                }
                if (good_other.n < 0) continue;
                Machine M2 = M;
                M2.tm[0][1] = shared_t;
                M2.alive[h] = 1; M2.num_alive++;
                M2.tm[h][side] = {(int8_t)side, -1, 0};
                M2.tm[h][1-side] = good_other;
                Trans m1_0 = (N1.b == 0) ? Trans{1, 1, (int16_t)h} : N1.other_arm;
                Trans m1_1 = (N1.b == 1) ? Trans{1, 1, (int16_t)h} : N1.other_arm;
                commit_merge(M2, N1.u, N1.v, m1_0, m1_1);
                Trans m2_0 = (N2.b == 0) ? Trans{1, 1, (int16_t)h} : N2.other_arm;
                Trans m2_1 = (N2.b == 1) ? Trans{1, 1, (int16_t)h} : N2.other_arm;
                if (m2_0.n == N1.v) m2_0.n = (int16_t)N1.u;
                if (m2_1.n == N1.v) m2_1.n = (int16_t)N1.u;
                commit_merge(M2, N2.u, N2.v, m2_0, m2_1);
                if (M2.verify_all(cases) && ensure_boot0(M2)) {
                    M = std::move(M2);
                    return true;
                }
            }
        }
    }
    return false;
}

static bool try_helper_multimerge(
    Machine& M, const vector<Case>& cases,
    const vector<uint64_t>& arm_ctx6_mask,
    const Analysis& A,
    mt19937& rng) {
    int h = -1;
    for (int q = M.protCount; q < M.max_states; ++q) if (!M.alive[q]) { h = q; break; }
    if (h < 0) return false;

    auto helper_trans_works = [&](Trans ht, int wr, int a) -> bool {
        for (uint64_t m = arm_ctx6_mask[a]; m; m &= m - 1) {
            int c = __builtin_ctzll(m);
            uint8_t t = (uint8_t)(wr | (c << 1));
            int pos = 1;
            if (ht.w) t |= (1u << pos); else t &= ~(1u << pos);
            pos += ht.d; int q = ht.n;
            LocalRes res = {-1, 0, false};
            for (int st = 0; st < 24; ++st) {
                if (q == M.HALT) { res = {(int16_t)M.HALT, 0, true}; break; }
                if (pos == -1) { res = {(int16_t)q, t, true}; break; }
                if (pos < -1 || pos >= 7) break;
                int bit = (t >> pos) & 1;
                const Trans& tr = M.tm[q][bit];
                if (tr.w) t |= (1u << pos); else t &= ~(1u << pos);
                pos += tr.d; q = tr.n;
            }
            if (!res.valid || !(res == A.want[a][c])) return false;
        }
        return true;
    };

    auto prev1_mask = [](uint64_t m) -> int {
        int pm = 0;
        for (; m; m &= m - 1) pm |= (1 << (__builtin_ctzll(m) & 1));
        return pm;
    };

    map<tuple<int, int, int>, vector<Trans>> single_ht;
    auto get_ht = [&](int a, int x, int wr) -> const vector<Trans>& {
        auto key = make_tuple(a, x, wr);
        auto it = single_ht.find(key);
        if (it != single_ht.end()) return it->second;
        vector<Trans> v;
        int u = a >> 1;
        for (int s : A.alive_all) {
            if (s == u) continue;
            for (int8_t dir : {(int8_t)-1, (int8_t)1}) {
                Trans ht = {(int8_t)x, dir, (int16_t)s};
                if (helper_trans_works(ht, wr, a)) v.push_back(ht);
            }
        }
        sort(v.begin(), v.end());
        return single_ht[key] = std::move(v);
    };

    struct Need { int u, v, b, wr; Trans other_arm; vector<Trans> T0, T1; };
    vector<Need> needs;
    for (size_t i = 0; i < A.mod_list.size(); ++i) {
        int u = A.mod_list[i];
        for (size_t j = i + 1; j < A.mod_list.size(); ++j) {
            int v = A.mod_list[j];
            for (int b = 0; b < 2; ++b) {
                int ob = 1 - b;
                Trans other_t; bool ob_ok = false;
                int au_o = 2 * u + ob, av_o = 2 * v + ob;
                if (M.tm[u][ob] == M.tm[v][ob]) { other_t = M.tm[u][ob]; ob_ok = true; }
                else if (arm_ctx6_mask[au_o] == 0) { other_t = M.tm[v][ob]; ob_ok = true; }
                else if (arm_ctx6_mask[av_o] == 0) { other_t = M.tm[u][ob]; ob_ok = true; }
                else if (A.want_ok[au_o] && A.want_ok[av_o]) {
                    const auto& lu = A.arm_lb[au_o]; const auto& lv = A.arm_lb[av_o];
                    size_t p1 = 0, p2 = 0;
                    while (p1 < lu.size() && p2 < lv.size()) {
                        if (lu[p1] == lv[p2]) {
                            int tp = lu[p1].n;
                            if (tp != u && tp != v) { other_t = lu[p1]; ob_ok = true; break; }
                            ++p1; ++p2;
                        } else if (lu[p1] < lv[p2]) ++p1; else ++p2;
                    }
                }
                if (!ob_ok) continue;

                int au = 2 * u + b, av = 2 * v + b;
                if (!A.want_ok[au] || !A.want_ok[av]) continue;
                int pmu = prev1_mask(arm_ctx6_mask[au]);
                int pmv = prev1_mask(arm_ctx6_mask[av]);
                if (!((pmu == 1 && pmv == 2) || (pmu == 2 && pmv == 1))) continue;
                int a0 = (pmu == 1) ? au : av;
                int a1 = (pmu == 2) ? au : av;
                for (int wr = 0; wr < 2; ++wr) {
                    const auto& T0 = get_ht(a0, 0, wr);
                    if (T0.empty()) continue;
                    const auto& T1 = get_ht(a1, 1, wr);
                    if (T1.empty()) continue;
                    needs.push_back({u, v, b, wr, other_t, T0, T1});
                }
            }
        }
    }

    if (needs.size() < 2) return false;
    shuffle(needs.begin(), needs.end(), rng);

    unordered_map<uint64_t, vector<int>> by_t0;
    auto enc = [](Trans t) -> uint64_t {
        return ((uint64_t)(t.w & 1) << 20) | ((uint64_t)(t.d > 0 ? 1 : 0) << 19) | (uint64_t)(t.n & 0xFFFF);
    };
    for (int idx = 0; idx < (int)needs.size(); ++idx)
        for (const Trans& t0 : needs[idx].T0) by_t0[enc(t0)].push_back(idx);

    for (auto& kv : by_t0) {
        auto& lst = kv.second;
        if (lst.size() < 2) continue;
        for (size_t a = 0; a < lst.size(); ++a) {
            const auto& N1 = needs[lst[a]];
            for (size_t b = a + 1; b < lst.size(); ++b) {
                const auto& N2 = needs[lst[b]];
                if (N1.v == N2.v || N1.u == N2.v || N1.v == N2.u || N1.u == N2.u) continue;
                auto bad_dst = [&](int dst) { return dst == N1.v || dst == N2.v || dst == N1.u || dst == N2.u; };
                Trans good_t0 = {-1, 0, -1}, good_t1 = {-1, 0, -1};
                for (const Trans& x : N1.T0) {
                    if (bad_dst(x.n)) continue;
                    if (binary_search(N2.T0.begin(), N2.T0.end(), x)) { good_t0 = x; break; }
                }
                if (good_t0.n < 0) continue;
                for (const Trans& x : N1.T1) {
                    if (bad_dst(x.n)) continue;
                    if (binary_search(N2.T1.begin(), N2.T1.end(), x)) { good_t1 = x; break; }
                }
                if (good_t1.n < 0) continue;

                Machine M2 = M;
                M2.alive[h] = 1; M2.num_alive++;
                M2.tm[h][0] = good_t0; M2.tm[h][1] = good_t1;
                Trans m1_0 = (N1.b == 0) ? Trans{(int8_t)N1.wr, 1, (int16_t)h} : N1.other_arm;
                Trans m1_1 = (N1.b == 1) ? Trans{(int8_t)N1.wr, 1, (int16_t)h} : N1.other_arm;
                commit_merge(M2, N1.u, N1.v, m1_0, m1_1);
                Trans m2_0 = (N2.b == 0) ? Trans{(int8_t)N2.wr, 1, (int16_t)h} : N2.other_arm;
                Trans m2_1 = (N2.b == 1) ? Trans{(int8_t)N2.wr, 1, (int16_t)h} : N2.other_arm;
                if (m2_0.n == N1.v) m2_0.n = (int16_t)N1.u;
                if (m2_1.n == N1.v) m2_1.n = (int16_t)N1.u;
                commit_merge(M2, N2.u, N2.v, m2_0, m2_1);
                if (M2.verify_all(cases)) {
                    M = std::move(M2);
                    return true;
                }
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    string spec_path = (argc > 1) ? argv[1] : "spec.txt";
    string out_prefix = (argc > 2) ? argv[2] : "out";
    int seconds = (argc > 3) ? atoi(argv[3]) : 15;
    int threads = (argc > 4) ? atoi(argv[4]) : 8;
    int reg0_slot = (argc > 5) ? atoi(argv[5]) : 0;
    string seed_tm_path = (argc > 6) ? argv[6] : "";

    Spec sp = load_spec(spec_path);
    cout << "Loaded spec: N=" << sp.N << " root=" << sp.root << " prot=" << sp.protCount
         << " guard=" << sp.guard_str << " init_addr=" << sp.init_addr << " reg0=" << reg0_slot
         << " cases=" << sp.cases.size() << " (" << threads << "T, " << seconds << "s)\n" << flush;

    Machine base;
    base.max_states = sp.N + 8;
    base.HALT = sp.HALT;
    base.root = sp.root;
    base.protCount = sp.protCount;
    base.root_h = sp.root_h;
    base.win_len = sp.win_len;
    base.reg0_slot = reg0_slot;
    for (char ch : sp.guard_str) base.guard_bits.push_back((uint8_t)(ch == '1' ? 1 : 0));
    for (char ch : sp.init_addr) base.init_addr_comp.push_back((uint8_t)(ch == '0' ? 1 : 0));
    base.tm.assign(base.max_states, {Trans{0, 1, 0}, Trans{1, 1, 0}});
    base.alive.assign(base.max_states, 0);
    for (int q = 0; q < sp.N; ++q) { base.tm[q] = sp.init_tm[q]; base.alive[q] = 1; }
    base.num_alive = sp.N;
    if (!seed_tm_path.empty()) {
        ifstream tin(seed_tm_path);
        if (!tin) { cerr << "Cannot open seed_tm " << seed_tm_path << "\n"; exit(1); }
        int s, sym, w, ns; char dch;
        int max_s = -1;
        vector<tuple<int,int,int,char,int>> trows;
        while (tin >> s >> sym >> w >> dch >> ns) {
            trows.push_back({s, sym, w, dch, ns});
            if (s > max_s) max_s = s;
        }
        int Ns = max_s + 1;
        base.max_states = Ns + 8;
        base.HALT = Ns;
        // Find root from g_chk3 (state 36, sym 0 -> root)!
        base.tm.assign(base.max_states, {Trans{0, 1, 0}, Trans{1, 1, 0}});
        base.alive.assign(base.max_states, 0);
        for (auto [qs, bs, ws, dc, nq] : trows) {
            base.tm[qs][bs] = {(int8_t)ws, (int8_t)(dc == 'R' ? 1 : -1), (int16_t)nq};
            base.alive[qs] = 1;
        }
        base.root = base.tm[36][0].n;
        base.num_alive = Ns;
        cout << "Warm-started from seed_tm=" << seed_tm_path << " Ns=" << Ns << " root=" << base.root << "\n" << flush;
    }
    assert(base.verify_all(sp.cases));
    int init_boot = base.check_blank_startup(0);
    auto t0 = chrono::steady_clock::now();
    vector<Machine> seeds = detect_mutual_bounce_seeds(base, sp.cases);
    // Add v11 protocol-unfreeze seed: (37, 1) -> (1, R, 7) (breaks j_cont2 self-loop!)
    if (base.protCount >= 39 && base.alive[37] && base.alive[7]) {
        Machine M37 = base;
        M37.tm[37][1] = {1, 1, 7};
        if (M37.verify_all(sp.cases)) seeds.push_back(M37);
    }
    double dt_mb = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "Base verified! num_alive=" << base.num_alive << " boot_steps=" << init_boot
         << " mutual_bounce_seeds=" << seeds.size() << " (" << dt_mb << "s)\n" << flush;

    auto t_start = chrono::steady_clock::now();
    atomic<int> global_best_eff(999);
    atomic<int> global_best_eff_c2(999);
    atomic<int> global_best_raw(999);
    atomic<int> global_best_no0(999);
    atomic<long long> total_trajs(0);
    mutex io_mtx, elite_mtx, seen_mtx;
    unordered_set<uint64_t> seen_hashes;
    vector<Machine> global_elite = seeds;

    auto hash_machine = [](const Machine& M) -> uint64_t {
        uint64_t h = 1469598103934665603ULL;
        for (int q = 1; q < M.max_states; ++q) {
            if (!M.alive[q]) continue;
            for (int b = 0; b < 2; ++b) {
                uint64_t v = ((uint64_t)q << 24) | ((uint64_t)(M.tm[q][b].w & 1) << 20)
                           | ((uint64_t)(M.tm[q][b].d > 0 ? 1 : 0) << 19)
                           | (uint64_t)(M.tm[q][b].n & 0xFFFF);
                h ^= v; h *= 1099511628211ULL;
            }
        }
        return h;
    };

    auto report_if_best = [&](const Machine& M, const vector<vector<int>>& visits,
                              const vector<vector<int>>& arm_visits,
                              const vector<uint64_t>& arm_ctx6_mask, int tid, long long traj) {
        int raw_states = M.num_alive;
        bool worth_boot = (raw_states <= global_best_raw.load() + 1) || (raw_states <= 191);
        if (!worth_boot) return;
        uint64_t mh = hash_machine(M);
        {
            lock_guard<mutex> lk(seen_mtx);
            if (seen_hashes.count(mh)) return;
            seen_hashes.insert(mh);
        }
        Analysis A = analyze_machine(M, arm_ctx6_mask);
        auto sr = M.find_best_startup(arm_visits, &A.arm_lb, &sp.cases, &visits);
        int eff_states = (sr.mode >= 0) ? (M.num_alive - (sr.mode >= 1 ? 1 : 0)) : 999;
        bool zero_used = !visits[0].empty();
        for (int q = 1; q < M.max_states && !zero_used; ++q)
            if (M.alive[q] && (M.tm[q][0].n == 0 || M.tm[q][1].n == 0)) zero_used = true;
        bool improved_raw = raw_states < global_best_raw.load();
        bool improved_eff = (sr.mode >= 0 && eff_states < global_best_eff.load());
        bool improved_c2 = (sr.mode >= 0 && sr.cand == 2 && eff_states < global_best_eff_c2.load());
        bool improved_no0 = (!zero_used && sr.mode == 0 && eff_states < global_best_no0.load());
        if (improved_raw || improved_eff || improved_c2 || improved_no0) {
            lock_guard<mutex> lk(io_mtx);
            bool save = false;
            bool is_no0_win = false;
            if (raw_states < global_best_raw.load()) { global_best_raw.store(raw_states); save = true; }
            if (sr.mode >= 0 && eff_states < global_best_eff.load()) { global_best_eff.store(eff_states); save = true; }
            if (sr.mode >= 0 && sr.cand == 2 && eff_states < global_best_eff_c2.load()) { global_best_eff_c2.store(eff_states); save = true; }
            if (!zero_used && sr.mode == 0 && eff_states < global_best_no0.load()) { global_best_no0.store(eff_states); save = true; is_no0_win = true; }
            if (save) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                cout << "[" << el << "s T" << tid << " traj=" << traj << "] raw=" << raw_states
                     << " boot_mode=" << sr.mode << " eff=" << (sr.mode >= 0 ? eff_states : -1)
                     << " cand=" << sr.cand << " no0=" << (!zero_used) << " boot_steps=" << sr.steps << "\n" << flush;
                if (sr.mode < 0 && improved_raw) {
                    auto s0 = sr; s0.mode = 0; s0.start_q = 0; s0.patch_t.n = -1;
                    string tm_str = M.export_tm(s0);
                    ofstream outr(out_prefix + "_raw" + to_string(raw_states) + ".tm");
                    outr << tm_str;
                }
                if (sr.mode >= 0) {
                    string tm_str = M.export_tm(sr);
                    string fn = out_prefix + "_" + to_string(eff_states) + (sr.cand == 2 ? "_c2" : "") + (is_no0_win ? "_no0" : "") + ".tm";
                    ofstream out(fn);
                    out << tm_str;
                }
            }
        }
    };

    auto worker = [&](int tid) {
        mt19937 rng((uint32_t)(3141592 + tid * 99991 + chrono::steady_clock::now().time_since_epoch().count()));
        vector<vector<int>> visits, arm_visits;
        vector<uint64_t> arm_ctx6_mask;

        long long traj = 0;
        while (true) {
            if (seconds < 0) {
                if (traj >= -seconds) break;
            } else {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= seconds) break;
            }
            ++traj; total_trajs++;

            Machine M = seeds[rng() % seeds.size()];
            if ((rng() % 100) < 35) {
                lock_guard<mutex> lk(elite_mtx);
                M = global_elite[rng() % global_elite.size()];
            }

            int stall = 0;
            while (stall < 4) {
                M.collect_info(sp.cases, visits, arm_visits, arm_ctx6_mask);
                bool dropped = false;
                int mod_min_w = (M.protCount >= 39) ? 37 : M.protCount;
                for (int q = mod_min_w; q < M.max_states; ++q) {
                    if (M.alive[q] && q != M.root && visits[q].empty()) {
                        M.alive[q] = 0; M.num_alive--; dropped = true;
                    }
                }
                if (dropped) { stall = 0; continue; }

                Analysis A = analyze_machine(M, arm_ctx6_mask);
                auto cands = find_merges(M, sp.cases, visits, arm_ctx6_mask, A);
                if (!cands.empty()) {
                    if (rng() % 3 == 0) {
                        sort(cands.begin(), cands.end(), [](const MergeCand& a, const MergeCand& b) {
                            return a.score > b.score;
                        });
                        int top = min((int)cands.size(), 5);
                        const auto& c = cands[rng() % top];
                        commit_merge(M, c.u, c.v, c.o0, c.o1);
                    } else {
                        const auto& c = cands[rng() % cands.size()];
                        commit_merge(M, c.u, c.v, c.o0, c.o1);
                    }
                    stall = 0; continue;
                }

                if (try_dissolve_state(M, sp.cases, visits, arm_ctx6_mask, A)) {
                    stall = 0; continue;
                }

                if (try_helper_multimerge(M, sp.cases, arm_ctx6_mask, A, rng)) {
                    stall = 0; continue;
                }

                // Exhaustive 1-edit neutral rewrite unlock BEFORE spending free (0,1)!
                if (M.num_alive <= global_best_raw.load() + 3) {
                    if (try_1edit_unlock_merge(M, sp.cases, visits, arm_visits, arm_ctx6_mask, A)) {
                        stall = 0; continue;
                    }
                }
                // ILS random neutral-rewrite perturbation BEFORE spending free (0,1)!
                if (stall < 2 && M.num_alive <= global_best_raw.load() + 3) {
                    vector<pair<int, Trans>> n_cands;
                    for (int u : A.mod_list) {
                        for (int b = 0; b < 2; ++b) {
                            int au = 2 * u + b;
                            if (!A.want_ok[au] || A.arm_lb[au].empty()) continue;
                            for (const Trans& nt : A.arm_lb[au]) {
                                if (nt != M.tm[u][b] && nt.n != 0) n_cands.push_back({au, nt});
                            }
                        }
                    }
                    if (!n_cands.empty()) {
                        int k_pert = 1 + (int)(rng() % 3);
                        int applied = 0;
                        for (int kk = 0; kk < k_pert * 3 && applied < k_pert; ++kk) {
                            auto [au, nt] = n_cands[rng() % n_cands.size()];
                            int u = au >> 1, b = au & 1;
                            if (!M.alive[u] || !M.alive[nt.n]) continue;
                            Trans orig = M.tm[u][b];
                            M.tm[u][b] = nt;
                            bool gok = true;
                            for (int ci : arm_visits[au]) if (!M.run_case(sp.cases[ci])) { gok = false; break; }
                            if (gok) ++applied;
                            else M.tm[u][b] = orig;
                        }
                        if (applied > 0) {
                            ++stall;
                            continue;
                        }
                    }
                }
                // Report clean in0==0 checkpoint BEFORE spending (0,1), so SAT LNS v2 can ALSO cash in (0,1)!
                if (stall == 2 && M.num_alive <= global_best_raw.load() + 2 && M.verify_all(sp.cases)) {
                    report_if_best(M, visits, arm_visits, arm_ctx6_mask, tid, traj);
                }
                // NOW spend free (0,1) half-state bridge / partial dissolve!
                if (try_partial_dissolve_and_free01(M, sp.cases, visits, arm_visits, arm_ctx6_mask, A)) {
                    stall = 0; continue;
                }
                if (try_free01_bridge(M, sp.cases, arm_visits, arm_ctx6_mask, A, rng)) {
                    stall = 0; continue;
                }
                ++stall;
            }

            if (M.verify_all(sp.cases)) {
                M.collect_info(sp.cases, visits, arm_visits, arm_ctx6_mask);
                report_if_best(M, visits, arm_visits, arm_ctx6_mask, tid, traj);
                if (M.num_alive <= global_best_raw.load() + 1) {
                    lock_guard<mutex> lk(elite_mtx);
                    if (global_elite.size() < 24) global_elite.push_back(M);
                    else {
                        int worst = 0;
                        for (int i = 1; i < (int)global_elite.size(); ++i)
                            if (global_elite[i].num_alive > global_elite[worst].num_alive) worst = i;
                        if (M.num_alive <= global_elite[worst].num_alive)
                            global_elite[worst] = M;
                    }
                }
            }
        }
    };

    vector<thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    cout << "Done! total_trajs=" << total_trajs.load()
         << " best_raw=" << global_best_raw.load()
         << " best_eff=" << global_best_eff.load()
         << " best_eff_c2=" << global_best_eff_c2.load() << "\n";
    return 0;
}
