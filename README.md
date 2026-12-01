**Disclaimer** *This repository contains work-in-progress, written largely by LLM. Its content has not been satisfactorily vetted. All claims should be understood as tentative, pending verification.* Novel constructions should be attributed to Gemini 4 Neon, under the guidance of the repository owner.

#### Current project status ####
- **ZF191** (2026-11-30): a 191-state binary Turing machine whose blank-tape behaviour is independent of ZF, with a complete Lean 4 proof. This lowers the known upper bound to **N_ZF ≤ 191**; the previous record was 192 states ([ZF192](https://github.com/jamesyc/BusyBeaver/tree/main/ZF192), James Chang, 2026-11-21; see the [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence)).

## This project ##
We are using LLM agents to push the Busy Beaver logical-independence frontier: to find ever smaller Turing machines whose behaviour from a blank tape cannot be decided by a given axiomatic theory, together with machine-checked proofs.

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

### Checks carried out so far ###
- Clean rebuild from an empty build directory and a freshly downloaded Mathlib cache: `Build completed successfully (1722 jobs)`. The only `sorry` warnings are the two statement placeholders in `Challenge.lean`.
- Axiom audit of both theorems: `[propext, Classical.choice, Quot.sound]`.
- The full dependency closures of the two theorem types, computed once in an environment importing only the Challenge and once importing only the Solution, are identical (247 constants each, including definition bodies, inductive types, constructors and recursors), and contain no `axiom` or `opaque`.
- Independent kernel replay: the exported closure was re-checked by the external type checker nanoda (0.4.19) with only the three axioms above permitted: `Checked 25462 declarations with no errors`.
- The three copies of the machine table in the Lean sources agree with `data/zf191.tm`; all 191 states are reachable from state 0; only two transitions enter the halt label.
- An independent C simulator reproduces the Lean startup checkpoints (step 7,951 and step 15,902) bit for bit, and runs ZF191 for 2×10¹⁰ steps without halting.

Not yet done: running `lake comparator` in its Linux sandbox. Its two checks (statement/solution agreement and the nanoda replay) were reproduced separately as above.

## Credits ##
ZF191 is a derivative of [ZF192](https://github.com/jamesyc/BusyBeaver/tree/main/ZF192) by James Chang (MIT License), and of the earlier record machines listed on the [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Logical_independence). The proof uses a vendored copy of the [Foundation](https://github.com/FormalizedFormalLogic/Foundation) Lean library, which keeps its own licence ([ZF191/Vendor/FOUNDATION_LICENSE](ZF191/Vendor/FOUNDATION_LICENSE)). We thank the [Busy Beaver Challenge](https://bbchallenge.org) community.

## License ##
MIT; see [LICENSE](LICENSE), with the upstream copyright notice retained. The vendored Foundation library is under its own licence.
