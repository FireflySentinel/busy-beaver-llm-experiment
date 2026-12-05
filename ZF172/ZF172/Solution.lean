module

public import Cryptids.Zf173.Equiv
public import Cryptids.Semantics.PA.Zf173.Link4
public import Cryptids.Semantics.PA.Adequacy

/-!
# ZF172: proofs

The theorems stated in `ZF172.Challenge` are proved in the vendored and patched
cryptids modules imported here:

* `ConjectureMachines.Zf173.Semantics.halts_candidate_iff_zfInconsistent` and
  `ConjectureMachines.Zf173.Semantics.not_halts_candidate` in `Cryptids.Zf173.Equiv`;
* `ConjectureMachines.Semantics.PA.paProvable_halts_zf173_iff_zfInconsistent` in
  `Cryptids.Semantics.PA.Zf173.Link4`;
* `ConjectureMachines.Semantics.PA.paHalts_holds_iff_halts` and
  `ConjectureMachines.Semantics.PA.paZFInconsistent_holds_iff_zfInconsistent` in
  `Cryptids.Semantics.PA.Adequacy`.
-/
