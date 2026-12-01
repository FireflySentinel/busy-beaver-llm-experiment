module
public import ZF191.Palomar.Physical
public import ZF191.Tape.Halting.SetTheorySentence
public import ZF191.Statement
public import ZF192Support.SetTheory.Omega.ModelStructure
public import ZF192Support.Palomar.SentenceTransport

@[expose] public section
namespace ZF191
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open ZF192Support.OmegaInterpretation

/-- The closed source sentence for blank-tape halting of the literal machine. -/
def haltSentence : PalomarZF192Theory.Formula := PalomarZF192Theory.ofFoundationSentence literal191PhysicalSentence

/-- Its meaning in every ZF model is the model-internal halting history. -/
theorem haltSentence_represents : PalomarZF191.Represents191 haltSentence := by
  refine ⟨PalomarZF192Theory.ofFoundationSentence_closed _, ?_⟩
  intro V E hn hm s
  let _ : Nonempty V := hn
  let _ : SetStructure V := ⟨fun y x => E x y⟩
  let _ : V↓[Language.set] ⊧* 𝗭𝗙 := PalomarZF192Theory.challenge_model_to_foundation hm
  let A := arithmeticTranslation.Model V
  have ht := DirectTranslation.Model.translate_iff (π := arithmeticTranslation) (M := V)
    (σ := ZF191.BinaryTape.physicalHaltSentence)
  rw [interpreted_structure_eq_standard (V := V)] at ht
  have hphys : (A↓[ℒₒᵣ] ⊧ ZF191.BinaryTape.physicalHaltSentence) ↔
      ZF191.BinaryTape.physicalHalts (M := A) := by
    simpa only [models_iff] using (ZF191.BinaryTape.physicalHaltSentence_eval (M := A))
  exact (PalomarZF192Theory.ofFoundationSentence_eval literal191PhysicalSentence s).trans
    (ht.trans (hphys.trans (PalomarZF191History.internalLinkedHalts_iff (V := V)).symm))

end ZF191
