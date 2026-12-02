**Disclaimer** *This repository contains work-in-progress, written largely by LLM. Its content has not been satisfactorily vetted. All claims should be understood as tentative, pending verification.* Novel constructions should be attributed to Gemini 4 Neon, Claude Fable 5.2 and Claude Opus 5.5.

#### Current project status ####
- **ZF185** (2026-12-01): a 185-state binary Turing machine whose blank-tape behaviour is independent of ZF, with a complete Lean 4 proof. This lowers the known upper bound to **N_ZF ≤ 185**. The [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence) currently lists ZF187.

## This project ##
We are using LLM agents to push the Busy Beaver logical-independence frontier: to find ever smaller Turing machines whose behaviour from a blank tape cannot be decided by a given axiomatic theory, together with machine-checked proofs.

## Machines ##
Each machine is deterministic with 2 symbols, working states `0..n−1`, a separate halt label `n`, started in state `0` on a two-sided all-zero tape.

| Machine | Date | Table | Statement | Proof |
|---|---|---|---|---|
| **ZF185** | 2026-12-01 | [zf185.tm](ZF185/data/zf185.tm) | [Challenge.lean](ZF185/ProofSources/ZF185/Challenge.lean) | [Solution.lean](ZF185/ProofSources/ZF185/Solution.lean) |
| ZF187 | 2026-12-01 | [zf187.tm](ZF187/data/zf187.tm) | [Challenge.lean](ZF187/ProofSources/ZF187/Challenge.lean) | [Solution.lean](ZF187/ProofSources/ZF187/Solution.lean) |
| ZF189 | 2026-11-30 | [zf189.tm](ZF189/data/zf189.tm) | [Challenge.lean](ZF189/ProofSources/ZF189/Challenge.lean) | [Solution.lean](ZF189/ProofSources/ZF189/Solution.lean) |
| ZF191 | 2026-11-30 | [zf191.tm](ZF191/data/zf191.tm) | [Challenge.lean](ZF191/ProofSources/ZF191/Challenge.lean) | [Solution.lean](ZF191/ProofSources/ZF191/Solution.lean) |

All four build on [ZF192](https://github.com/jamesyc/BusyBeaver/tree/main/ZF192) (James Chang, 2026-11-21).

### How each machine differs from the previous one ###
- **ZF185** (from ZF187): ZF185 keeps the ZF187 gate, the reuse of the blank-entry state and the Vendor library. In the register program, a fresh fetch with an exhausted residual now copies the candidate counter into a register and lets the decoder start from seed 0 (one shift, then the counter as residual), which skips the decoding loop and removes one program node; the resolved program differs from ZF192 at a single instruction. With the earlier register order this rewrite breaks the blank-tape startup: at the end of startup the outermost register block does not exist yet, and the first operation on it must be an increment. ZF185 therefore puts in the outermost slot the first register that the startup increments, which also frees a selection-chain merge that the old order could not use, and the blank-tape startup is allowed to end in a different clean fetch frame (candidate counter 3 instead of 2, all other registers 0), which the standard run passes through after 22,462 steps. The blank-tape startup reaches that frame after 67,158 steps. The 18 changed Support files are listed in [ZF185/provenance/SUPPORT_CHANGES.md](ZF185/provenance/SUPPORT_CHANGES.md); the table was found with [ZF185/synth](ZF185/synth).
- **ZF187** (from ZF189): ZF187 keeps the ZF189 Support library and gate unchanged (byte-for-byte). It removes the dedicated blank-entry state: state `0` starts the blank run on reading 0 and serves as a decoder state on reading 1, so the machine has a single halting transition (`161 0 → 0 L 187`). The same reuse of the blank-entry state appears in Elliot Glazer's published PA184 table. A `clear 1` leaf is fused and the decoder/control table is re-synthesized with a synthesizer that no longer keeps several protocol states fixed ([ZF187/synth](ZF187/synth)). The blank-tape startup reaches the source frame after 15,908 steps.
- **ZF189** (from ZF191): ZF189 keeps the ZF191 register permutation and adds a new gate: the gate formula is rewritten as a negative-matrix, non-pointed gate (the formula comes from Elliot Glazer's research notes), the two roles inside the gate are swapped, and the register-program tree is re-associated. The decoder/control table is re-synthesized ([ZF189/synth](ZF189/synth)). Unlike ZF191, this changes the Support library (43 files, including a new hull lemma and a proof that the new gate is valid in every ZF model); `Vendor/` is still byte-for-byte identical to ZF192. The blank-tape startup reaches the source frame after 15,902 steps.
- **ZF191** (from ZF192): ZF191 reuses the ZF192 architecture: a contextual scanner and a seven-control arithmetic engine running a nine-register proof search. The nine physical register slots are permuted and the decoder/control table is re-synthesized ([ZF191/synth](ZF191/synth)), which saves one state. The verified blank-tape startup reaches the source frame after 15,902 steps (ZF192: 44,181). `ZF191/Support` and `ZF191/Vendor` are byte-for-byte identical to the upstream ZF192 project. Only the machine instantiation changes: the table, the register bijection, decoder and control data, and the startup checkpoints.

## What is proved ##
For each machine ZF*n*, the Lean 4.35.0 proof establishes, to the same statement standard as ZF192:

1. `PalomarZFn.exactnClaim`: there is a closed set-theoretic sentence *H* which, in every model of ZF (including models with nonstandard natural numbers), expresses that the machine halts from the blank tape, such that if ZF is consistent then ZF does not prove ¬*H*, and if ZF is arithmetically Σ₁-sound then ZF proves neither *H* nor ¬*H*.
2. `PalomarZFn.nonhalting_of_consistent`: if ZF is consistent, the machine never halts from the blank tape.

`Challenge.lean` imports only `Std`. Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`; there is no `sorry` outside the two statement placeholders in `Challenge.lean`.

## Checks ##
Every machine was rebuilt from scratch and re-checked by a separate agent: axiom audit, identical dependency closures for the Challenge and Solution statements (nanoda replay for ZF187–ZF191, `lake comparator --paranoid` with six kernels for ZF185), and an independent simulator running the machine for 2×10¹⁰ steps without halting. Palomar preflight (including Comparator) passes for ZF187–ZF191.

Reproduce (requires `elan` and `python3`; a clean build is about 1,730 jobs and 8 GB of disk with the Mathlib cache):
```bash
cd ZF185   # or ZF187, ZF189, ZF191
lake exe cache get
LEAN_NUM_THREADS=3 bash scripts/check.sh --full
```

## Credits ##
These machines are derivatives of [ZF192](https://github.com/jamesyc/BusyBeaver/tree/main/ZF192) by James Chang (MIT License), and of the earlier record machines listed on the [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence). The proof uses a vendored copy of the [Foundation](https://github.com/FormalizedFormalLogic/Foundation) Lean library, which keeps its own licence ([ZF191/Vendor/FOUNDATION_LICENSE](ZF191/Vendor/FOUNDATION_LICENSE)). The negative-matrix gate formula comes from [Elliot Glazer's research notes](https://github.com/elliotglazer/busy-beaver/blob/ee9604abf55dcbb6b7e3bf4b4cc05a4b0b39e403/research-notes/k215-optimization/research/k-schema.txt), and the reuse of the blank-entry state follows his [PA184](https://github.com/elliotglazer/busy-beaver/tree/pa184-pra-v3.0) table. We thank the [Busy Beaver Challenge](https://bbchallenge.org) community.

## License ##
MIT; see [LICENSE](LICENSE), with the upstream copyright notice retained. The vendored Foundation library is under its own licence.
