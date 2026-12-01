module
public import ZF191.Proof.Calibration
public import ZF191.Palomar.Representation
public import ZF191.Proof.SigmaSoundness
public import ZF192Support.Palomar.SigmaSoundness
public import ZF192Support.Independence.Theory.Consistency

@[expose] public section
namespace ZF191

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open ZF192Support.OmegaInterpretation ZF192Support.Independence

/-- The compared claim, given a calibrated arithmetic theory. -/
theorem exact191Claim_of_calibration {T : ArithmeticTheory} [T.Δ₁]
    (hT : Calibration T literal191PhysicalSentence) : PalomarZF191.Exact191Claim := by
  have sigma : PalomarZF192Theory.ArithmeticSigma1Sound → ArithmeticSigma1SoundZF :=
    SigmaBridge.standalone_sound_implies_production
  refine ⟨haltSentence, haltSentence_represents, fun hc hp => ?_, fun hs => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have := PalomarZF192Theory.consistent_iff_foundation.mp hc
    exact neg_unprovable_of_calibration hT
      ((PalomarZF192Theory.provable_neg_ofFoundationSentence_iff literal191PhysicalSentence).mp hp)
  · exact literal191_physical_unprovable (sigma hs)
      ((PalomarZF192Theory.provable_ofFoundationSentence_iff literal191PhysicalSentence).mp hp)
  · have := (sigma hs).consistent
    exact neg_unprovable_of_calibration hT
      ((PalomarZF192Theory.provable_neg_ofFoundationSentence_iff literal191PhysicalSentence).mp hp)


theorem calibration :
    Calibration (ZF192Support.Halting.theoryT ZF192Support.Halting.tmpl) literal191PhysicalSentence where
  base := ZF192Support.Halting.base
  consistent := fun hZF => by have := hZF; exact ZF192Support.Halting.consistent
  internal := ZF191.internal ZF192Support.Halting.tmpl ZF192Support.Halting.interpFacts ZF192Support.Halting.markAx_U
  absorb := fun _ h => ZF192Support.Halting.absorb h

end ZF191

namespace PalomarZF191

theorem exact191Claim : Exact191Claim := ZF191.exact191Claim_of_calibration ZF191.calibration

theorem nonhalting_of_consistent (h : PalomarZF192Theory.Consistent) :
    ¬ BinaryTape.Halts machine (BinaryTape.zc 0 [] []) := by
  have table_eq : PalomarZF191History.literalRows = M191.literalRows := rfl
  have machine_eq : machine = M191.literal := by
    unfold machine M191.literal M191.tmOf
    rw [table_eq]
  rw [machine_eq]
  letI := PalomarZF192Theory.consistent_iff_foundation.mp h
  exact ZF191.literal191_nonhalting_of_foundation_consistent

end PalomarZF191
