module
public import ZF189.Palomar.Physical
public import ZF189.Tape.Halting.SetTheorySentence
public import ZF189.Statement
public import ZF192Support.SetTheory.Omega.ModelStructure
public import ZF192Support.Palomar.SentenceTransport

@[expose] public section
namespace ZF189
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open ZF192Support.OmegaInterpretation

/-- The closed source sentence for blank-tape halting of the literal machine. -/
def haltSentence : PalomarZF192Theory.Formula := PalomarZF192Theory.ofFoundationSentence literal189PhysicalSentence

/-- Its meaning in every ZF model is the model-internal halting history. -/
theorem haltSentence_represents : PalomarZF189.Represents189 haltSentence := by
  refine ⟨PalomarZF192Theory.ofFoundationSentence_closed _, ?_⟩
  intro V E hn hm s
  let _ : Nonempty V := hn
  let _ : SetStructure V := ⟨fun y x => E x y⟩
  let _ : V↓[Language.set] ⊧* 𝗭𝗙 := PalomarZF192Theory.challenge_model_to_foundation hm
  let A := arithmeticTranslation.Model V
  have ht := DirectTranslation.Model.translate_iff (π := arithmeticTranslation) (M := V)
    (σ := ZF189.BinaryTape.physicalHaltSentence)
  rw [interpreted_structure_eq_standard (V := V)] at ht
  have hphys : (A↓[ℒₒᵣ] ⊧ ZF189.BinaryTape.physicalHaltSentence) ↔
      ZF189.BinaryTape.physicalHalts (M := A) := by
    simpa only [models_iff] using (ZF189.BinaryTape.physicalHaltSentence_eval (M := A))
  exact (PalomarZF192Theory.ofFoundationSentence_eval literal189PhysicalSentence s).trans
    (ht.trans (hphys.trans (PalomarZF189History.internalLinkedHalts_iff (V := V)).symm))

end ZF189
