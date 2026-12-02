# ZF192Support changes in ZF185 (N7 fetch rewrite)

ZF185 reuses James Chang's ZF192Support (as shipped unchanged in ZF191/ZF189/ZF187) except for the
files below. Vendor/Foundation is unchanged (hashes in VENDORED_FOUNDATION_HASHES.json).

## Register program
- `Machine/RegisterProgram/TreeData.lean`: `node41 := .node 4 node37 node61` (was `node40 = (inc 8, node39)`;
  `node40` removed, `node61 = (inc 7, node39)` moved up). The resolved program differs from ZF192 at exactly one
  instruction: pc 28 is `.inc 5 29` (logical R7) instead of `.inc 1 29` (logical R8). Leaf count, paths and
  every jump target are unchanged.
- `Machine/RegisterProgram/Initial.lean`: calibrated start has logical R0 = 3 (was 2).

## Fetch (native)
With an exhausted residual, the fresh refill now copies the counter n into logical R7; the decoder then sees
seed 0 and adds R7 into the residual, which is exactly the state reached by decoding seed `cantor 0 n`
(command SHIFT with residual n). A positive residual is fetched exactly as before.
- `Execution/Registers/Scheduler/FetchSteps.lean`: `setY`, `setY_self`; `fetch_step28_inc` for `.inc 5 29`.
- `Execution/Registers/Scheduler/FetchLoops.lean`: drain loop copies into register 5.
- `Execution/Registers/Arithmetic/UnpairLoop.lean`: `unpair_to_input_y`, `unpair_add_y` (Cantor loop with an
  initial value in register 5; the existing loop lemma already covered this case).
- `Execution/Registers/Arithmetic/ResidualUnpair.lean`: `native_unpair_y`.
- `Execution/Registers/Scheduler/Fetch.lean`, `FetchDispatch.lean`: fresh fetch selects seed `cantor 0 n`.

## Scheduler
Fresh candidate n now starts at pointer `cantor 0 n + 1` (one SHIFT, then residual n) instead of `n + 1`.
- `Execution/Commands/Scheduler/CandidateSummary.lean`, `CandidateBoundary.lean`: candidate step/halt/entry.
- `Execution/Registers/Scheduler/FreshFetch.lean` (`fresh_fetch_shift`, `commandCode_eq_shift`),
  `FreshHistory.lean`, `CandidateOutcome.lean`, `SummaryHistory.lean`, `Initial.lean` (start 3),
  `Soundness.lean`; `Execution/Commands/Scheduler/Soundness.lean`.
- `Execution/Commands/Compiler/Complete.lean`: the AX-first refutation program (code c >= 2) is kept as
  `literalCRefutation_program`; the halting fresh candidate is c+1 >= 3, which first runs one SHIFT (halting at
  once if t+h = 1) and then enters the program from the shifted store; the two run histories are concatenated.
  Soundness is unaffected because SHIFT preserves the sound-store invariant.
