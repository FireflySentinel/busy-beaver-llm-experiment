module
public import ZF187.Tape.History
public import ZF192Support.SetTheory.Omega.Translation

@[expose] public section
namespace ZF187
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory ZF192Support.OmegaInterpretation

/-- The literal halting predicate read in the natural numbers of ZF. -/
def literal187PhysicalSentence : SetTheorySentence :=
 arithmeticTranslation.translate BinaryTape.physicalHaltSentence
end ZF187
