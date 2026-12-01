module
public import ZF189.Proof.Calibration
public import ZF189.Palomar.Representation
public import ZF189.Proof.SigmaSoundness
public import ZF192Support.Palomar.SigmaSoundness
public import ZF192Support.Independence.Theory.Consistency

@[expose] public section
namespace ZF189

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open ZF192Support.OmegaInterpretation ZF192Support.Independence

/-- The compared claim, given a calibrated arithmetic theory. -/
theorem exact189Claim_of_calibration {T : ArithmeticTheory} [T.Δ₁]
    (hT : Calibration T literal189PhysicalSentence) : PalomarZF189.Exact189Claim := by
  have sigma : PalomarZF192Theory.ArithmeticSigma1Sound → ArithmeticSigma1SoundZF :=
    SigmaBridge.standalone_sound_implies_production
  refine ⟨haltSentence, haltSentence_represents, fun hc hp => ?_, fun hs => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have := PalomarZF192Theory.consistent_iff_foundation.mp hc
    exact neg_unprovable_of_calibration hT
      ((PalomarZF192Theory.provable_neg_ofFoundationSentence_iff literal189PhysicalSentence).mp hp)
  · exact literal189_physical_unprovable (sigma hs)
      ((PalomarZF192Theory.provable_ofFoundationSentence_iff literal189PhysicalSentence).mp hp)
  · have := (sigma hs).consistent
    exact neg_unprovable_of_calibration hT
      ((PalomarZF192Theory.provable_neg_ofFoundationSentence_iff literal189PhysicalSentence).mp hp)


theorem calibration :
    Calibration (ZF192Support.Halting.theoryT ZF192Support.Halting.tmpl) literal189PhysicalSentence where
  base := ZF192Support.Halting.base
  consistent := fun hZF => by have := hZF; exact ZF192Support.Halting.consistent
  internal := ZF189.internal ZF192Support.Halting.tmpl ZF192Support.Halting.interpFacts ZF192Support.Halting.markAx_U
  absorb := fun _ h => ZF192Support.Halting.absorb h

end ZF189

namespace PalomarZF189

theorem exact189Claim : Exact189Claim := ZF189.exact189Claim_of_calibration ZF189.calibration

theorem nonhalting_of_consistent (h : PalomarZF192Theory.Consistent) :
    ¬ BinaryTape.Halts machine (BinaryTape.zc 0 [] []) := by
  have table_eq : PalomarZF189History.literalRows = M189.literalRows := rfl
  have machine_eq : machine = M189.literal := by
    unfold machine M189.literal M189.tmOf
    rw [table_eq]
  rw [machine_eq]
  letI := PalomarZF192Theory.consistent_iff_foundation.mp h
  exact ZF189.literal189_nonhalting_of_foundation_consistent

end PalomarZF189
