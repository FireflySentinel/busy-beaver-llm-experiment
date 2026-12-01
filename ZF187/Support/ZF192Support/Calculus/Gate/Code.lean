module
public import ZF192Support.Calculus.Gate.Assignments
public import ZF192Support.Calculus.Gate.Literal
@[expose] public section
namespace CCodeSoundness
universe u
variable {α : Type u}
def pointedGateCode (a d h : Nat) : Nat :=
  let allC := allCode d (impCode (memCode d a) a)
  let reqS := allCode d (impCode allC a)
  let sub  := allCode a (impCode (memCode a h) (memCode a d))
  let step := allCode h (impCode sub reqS)
  let clos := allCode d (impCode (allCode h (impCode step a)) (impCode (memCode d a) 1))
  let body := impCode reqS (impCode clos 1)
  impCode (impCode (impCode (eqCode h d) (allCode a (eqCode h d)))
    (impCode (impCode (memCode h d) (allCode a (memCode h d))) (allCode a body))) 1

end CCodeSoundness
