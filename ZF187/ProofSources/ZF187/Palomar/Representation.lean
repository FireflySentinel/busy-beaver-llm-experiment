module
public import ZF187.Palomar.Physical
public import ZF187.Tape.Halting.SetTheorySentence
public import ZF187.Statement
public import ZF192Support.SetTheory.Omega.ModelStructure
public import ZF192Support.Palomar.SentenceTransport

@[expose] public section
namespace ZF187
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open ZF192Support.OmegaInterpretation

/-- The closed source sentence for blank-tape halting of the literal machine. -/
def haltSentence : PalomarZF192Theory.Formula := PalomarZF192Theory.ofFoundationSentence literal187PhysicalSentence

/-- Its meaning in every ZF model is the model-internal halting history. -/
theorem haltSentence_represents : PalomarZF187.Represents187 haltSentence := by
  refine ⟨PalomarZF192Theory.ofFoundationSentence_closed _, ?_⟩
  intro V E hn hm s
  let _ : Nonempty V := hn
  let _ : SetStructure V := ⟨fun y x => E x y⟩
  let _ : V↓[Language.set] ⊧* 𝗭𝗙 := PalomarZF192Theory.challenge_model_to_foundation hm
  let A := arithmeticTranslation.Model V
  have ht := DirectTranslation.Model.translate_iff (π := arithmeticTranslation) (M := V)
    (σ := ZF187.BinaryTape.physicalHaltSentence)
  rw [interpreted_structure_eq_standard (V := V)] at ht
  have hphys : (A↓[ℒₒᵣ] ⊧ ZF187.BinaryTape.physicalHaltSentence) ↔
      ZF187.BinaryTape.physicalHalts (M := A) := by
    simpa only [models_iff] using (ZF187.BinaryTape.physicalHaltSentence_eval (M := A))
  exact (PalomarZF192Theory.ofFoundationSentence_eval literal187PhysicalSentence s).trans
    (ht.trans (hphys.trans (PalomarZF187History.internalLinkedHalts_iff (V := V)).symm))

end ZF187
