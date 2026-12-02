**Disclaimer** *This repository contains work-in-progress, written largely by LLM. Its content has not been satisfactorily vetted. All claims should be understood as tentative, pending verification.* Novel constructions should be attributed to Gemini 4 Neon, Claude Fable 5.2 and Claude Opus 5.5.

#### Current project status ####
- **ZF185** (2026-12-01): a 185-state binary Turing machine whose blank-tape behaviour is independent of ZF, with a complete Lean 4 proof. This lowers the known upper bound to **N_ZF ≤ 185**.
- **ZF187** (2026-12-01): the previous step, 187 states, now listed as the record on the [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence).
- **ZF189** (2026-11-30): the previous step, 189 states.
- **ZF191** (2026-11-30): the previous step, 191 states (before it: [ZF192](https://github.com/jamesyc/BusyBeaver/tree/main/ZF192), James Chang, 2026-11-21).

## This project ##
We are using LLM agents to push the Busy Beaver logical-independence frontier: to find ever smaller Turing machines whose behaviour from a blank tape cannot be decided by a given axiomatic theory, together with machine-checked proofs.

## ZF185 ##
A deterministic Turing machine with 2 symbols, 185 working states (`0..184`), a separate halt label `185`, and 370 transitions, started in state `0` on a two-sided all-zero tape.

- Exact machine: [ZF185/data/zf185.tm](ZF185/data/zf185.tm)
- Standalone statement: [ZF185/ProofSources/ZF185/Challenge.lean](ZF185/ProofSources/ZF185/Challenge.lean) (imports only `Std`)
- Proof: [ZF185/ProofSources/ZF185/Solution.lean](ZF185/ProofSources/ZF185/Solution.lean) (no `sorry`)

Compact table (`<write><move><next>` for read 0, then read 1; `H` = halt):
```
1R92,1L148_1L2,1L1_1R4,0L1_0R29,1L4_0R5,0R6_0R3,1R5_0R7,1L6_1R28,1L2_0L1,1L8_0L8,1L9_0L9,1L10, ...
```

The theorems `PalomarZF185.exact185Claim` and `PalomarZF185.nonhalting_of_consistent` state the same as their ZF191 counterparts below, for this machine, and depend only on `propext`, `Classical.choice`, `Quot.sound`.

### How ZF185 differs from ZF187 ###
ZF185 keeps the ZF187 gate, the reuse of the blank-entry state and the Vendor library, with a modified register program and a re-synthesized table. The changed Support files are listed in [ZF185/provenance/SUPPORT_CHANGES.md](ZF185/provenance/SUPPORT_CHANGES.md); the table was found with [ZF185/synth](ZF185/synth).

### Checks ###
- Clean rebuild (1,728 jobs); no `sorry` outside the two statement placeholders in `Challenge.lean`.
- Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator --paranoid` is accepted by the Lean paranoid, lean4lean, nanoda, con-leche, con-ron and default kernels.
- An independent C simulator reproduces the startup checkpoint; ZF185 runs for 2×10¹⁰ steps without halting.

Reproduce with `cd ZF185 && lake exe cache get && LEAN_NUM_THREADS=3 bash scripts/check.sh --full`.

## ZF187 ##
A deterministic Turing machine with 2 symbols, 187 working states (`0..186`), a separate halt label `187`, and 374 transitions, started in state `0` on a two-sided all-zero tape.

- Exact machine: [ZF187/data/zf187.tm](ZF187/data/zf187.tm)
- Standalone statement: [ZF187/ProofSources/ZF187/Challenge.lean](ZF187/ProofSources/ZF187/Challenge.lean) (imports only `Std`)
- Proof: [ZF187/ProofSources/ZF187/Solution.lean](ZF187/ProofSources/ZF187/Solution.lean) (no `sorry`)

Compact table (`<write><move><next>` for read 0, then read 1; `H` = halt):
```
1R93,1L151_1L2,1L1_1R4,0L1_0R29,1L4_0R5,0R6_0R3,1R5_0R7,1L6_1R28,1L2_0L1,1L8_0L8,1L9, ...
```

The theorems `PalomarZF187.exact187Claim` and `PalomarZF187.nonhalting_of_consistent` state the same as their ZF191 counterparts below, for this machine, and depend only on `propext`, `Classical.choice`, `Quot.sound`.

### How ZF187 differs from ZF189 ###
ZF187 keeps the ZF189 Support library and gate unchanged (byte-for-byte). It removes the dedicated blank-entry state: state `0` starts the blank run on reading 0 and serves as a decoder state on reading 1, so the machine has a single halting transition (`161 0 → 0 L 187`). The same reuse of the blank-entry state appears in Elliot Glazer's published PA184 table. A `clear 1` leaf is fused and the decoder/control table is re-synthesized with a synthesizer that no longer keeps several protocol states fixed ([ZF187/synth](ZF187/synth)). The blank-tape startup reaches the source frame after 15,908 steps.

### Checks ###
- Clean rebuild (1,722 jobs); no `sorry` outside the two statement placeholders in `Challenge.lean`.
- Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- The Challenge and Solution statements have identical dependency closures; an independent nanoda replay checked 25,450 declarations with no errors.
- Independent Python and C simulators reproduce the startup checkpoints; ZF187 runs for 2×10¹⁰ steps without halting.

Reproduce with `cd ZF187 && lake exe cache get && LEAN_NUM_THREADS=3 bash scripts/check.sh --full`.

## ZF189 ##
A deterministic Turing machine with 2 symbols, 189 working states (`0..188`), a separate halt label `189`, and 378 transitions, started in state `0` on a two-sided all-zero tape.

- Exact machine: [ZF189/data/zf189.tm](ZF189/data/zf189.tm)
- Standalone statement: [ZF189/ProofSources/ZF189/Challenge.lean](ZF189/ProofSources/ZF189/Challenge.lean) (imports only `Std`)
- Proof: [ZF189/ProofSources/ZF189/Solution.lean](ZF189/ProofSources/ZF189/Solution.lean) (no `sorry`)

Compact table (`<write><move><next>` for read 0, then read 1; `H` = halt):
```
1L53,1RH_1L2,1L1_1R4,0L1_0R29,1L4_0R5,0R6_0R3,1R5_0R7,1L6_1R28,1L2_0L1,1L8_0L8,1L9, ...
```

The theorems `PalomarZF189.exact189Claim` and `PalomarZF189.nonhalting_of_consistent` state the same as their ZF191 counterparts below, for this machine, and depend only on `propext`, `Classical.choice`, `Quot.sound`.

### How ZF189 differs from ZF191 ###
ZF189 keeps the ZF191 register permutation and adds a new gate: the gate formula is rewritten as a negative-matrix, non-pointed gate (the formula comes from Elliot Glazer's research notes), the two roles inside the gate are swapped, and the register-program tree is re-associated. The decoder/control table is re-synthesized ([ZF189/synth](ZF189/synth)). Unlike ZF191, this changes the Support library (43 files, including a new hull lemma and a proof that the new gate is valid in every ZF model); `Vendor/` is still byte-for-byte identical to ZF192. The blank-tape startup reaches the source frame after 15,902 steps.

### Checks ###
- Clean rebuild (1,722 jobs); no `sorry` outside the two statement placeholders in `Challenge.lean`.
- Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- The Challenge and Solution statements have identical dependency closures; an independent nanoda replay checked 25,451 declarations with no errors.
- An independent C simulator reproduces the startup checkpoints and runs ZF189 for 2×10¹⁰ steps without halting.

Reproduce with `cd ZF189 && lake exe cache get && LEAN_NUM_THREADS=3 bash scripts/check.sh --full`.

## ZF191 ##
A deterministic Turing machine with 2 symbols, 191 working states (`0..190`), a separate halt label `191`, and 382 transitions, started in state `0` on a two-sided all-zero tape.

- Exact machine: [ZF191/data/zf191.tm](ZF191/data/zf191.tm)
- Standalone statement: [ZF191/ProofSources/ZF191/Challenge.lean](ZF191/ProofSources/ZF191/Challenge.lean) (imports only `Std`)
- Proof: [ZF191/ProofSources/ZF191/Solution.lean](ZF191/ProofSources/ZF191/Solution.lean) (does not import the Challenge; no `sorry`)

Compact table (`<write><move><next>` for read 0, then read 1; `H` = halt):
```
1L54,1RH_1L2,1L1_1R4,0L1_0R29,1L4_0R6,0R5_0R7,1L5_0R3,1R6_1R28,1L2_0L1,1L8_0L8, ...
```
(full table in [ZF191/data/zf191.tm](ZF191/data/zf191.tm))

The Lean 4.35.0 proof establishes, to the same statement standard as ZF192:

1. `PalomarZF191.exact191Claim`: there is a closed set-theoretic sentence *H* which, in every model of ZF (including models with nonstandard natural numbers), expresses that ZF191 halts from the blank tape, such that if ZF is consistent then ZF does not prove ¬*H*, and if ZF is arithmetically Σ₁-sound then ZF proves neither *H* nor ¬*H*.
2. `PalomarZF191.nonhalting_of_consistent`: if ZF is consistent, ZF191 never halts from the blank tape.

Both theorems depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`.

### How ZF191 differs from ZF192 ###
ZF191 reuses the ZF192 architecture: a contextual scanner and a seven-control arithmetic engine running a nine-register proof search. The nine physical register slots are permuted and the decoder/control table is re-synthesized ([ZF191/synth](ZF191/synth)), which saves one state. The verified blank-tape startup reaches the source frame after 15,902 steps (ZF192: 44,181).

`ZF191/Support` and `ZF191/Vendor` are byte-for-byte identical to the upstream ZF192 project. Only the machine instantiation changes: the table, the register bijection, decoder and control data, and the startup checkpoints.

### Reproduction ###
Requires `elan` (Lean 4.35.0) and `python3`.
```bash
cd ZF191
lake exe cache get
LEAN_NUM_THREADS=3 bash scripts/check.sh --full
```
A clean build is 1,722 jobs (under 8 minutes on a laptop, about 8 GB of disk with the Mathlib cache).

### Checks ###
- Clean rebuild (1,722 jobs); no `sorry` outside the two statement placeholders in `Challenge.lean`.
- Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- The Challenge and Solution statements have identical dependency closures; an independent nanoda replay checked 25,462 declarations with no errors.
- An independent C simulator reproduces the startup checkpoints and runs ZF191 for 2×10¹⁰ steps without halting.
- Palomar preflight (including Comparator): pass.

## Credits ##
ZF185, ZF187, ZF189 and ZF191 are derivatives of [ZF192](https://github.com/jamesyc/BusyBeaver/tree/main/ZF192) by James Chang (MIT License), and of the earlier record machines listed on the [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence). The proof uses a vendored copy of the [Foundation](https://github.com/FormalizedFormalLogic/Foundation) Lean library, which keeps its own licence ([ZF191/Vendor/FOUNDATION_LICENSE](ZF191/Vendor/FOUNDATION_LICENSE)). The negative-matrix gate formula in ZF189, ZF187 and ZF185 comes from [Elliot Glazer's research notes](https://github.com/elliotglazer/busy-beaver/blob/ee9604abf55dcbb6b7e3bf4b4cc05a4b0b39e403/research-notes/k215-optimization/research/k-schema.txt), and the reuse of the blank-entry state in ZF187 and ZF185 follows his [PA184](https://github.com/elliotglazer/busy-beaver/tree/pa184-pra-v3.0) table. We thank the [Busy Beaver Challenge](https://bbchallenge.org) community.

## License ##
MIT; see [LICENSE](LICENSE), with the upstream copyright notice retained. The vendored Foundation library is under its own licence.
