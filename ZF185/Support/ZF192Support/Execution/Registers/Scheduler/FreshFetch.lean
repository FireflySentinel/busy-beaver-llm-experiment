module
public import ZF192Support.Execution.Registers.Scheduler.CommandHistory
public import ZF192Support.Execution.Commands.Code
@[expose] public section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeCommands
open ZF192Support.NativeSource ZF192Support.NativeFetch ZF192Support.ModelCommands ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- N7 fresh fetch: counter n with an exhausted residual dispatches to SHIFT with residual n
and counter n+1 (the decoded seed is `cantor 0 n = commandCode .shift n`). -/
theorem fresh_fetch_shift (n:M) (s:Store M) :
 nativeReaches (commandState 25 n 0 0 s) (bodyEntry .shift (n+1) n s) := by
 have ht:=native_fetch_dispatch (commandFrame s) n 0
 simp only [if_pos rfl] at ht
 have hp0:modelPredecessor (0:M)=0 := by
  symm; apply (predecessorGraph_value _ _).mp
  exact (predecessorGraph_eval _ _).mpr (Or.inl ⟨rfl,rfl⟩)
 simpa [fetchStart,fetchState,cleanFrame,commandFrame,commandState,commandEntry,bodyEntry,
  modelUnpairLeft_pair,modelUnpairRight_pair,dispatchTarget,hp0] using ht
lemma commandCode_eq_shift {c:Command M} {tail n:M} (h:commandCode c tail=modelCantor 0 n) :
 c=.shift ∧ tail=n := by
 cases c with
 | shift =>
   have hr:=congrArg modelUnpairRight h
   simp only [commandCode,modelUnpairRight_pair] at hr
   exact ⟨rfl,hr⟩
 | mp x =>
   have hl:=congrArg modelUnpairLeft h
   simp only [commandCode,modelUnpairLeft_pair] at hl
   exact absurd hl (by simp)
 | ax a x y =>
   have hl:=congrArg modelUnpairLeft h
   simp only [commandCode,modelUnpairLeft_pair] at hl
   exact absurd hl (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:M)<2) le_add_self))
lemma fresh_first_step (hc:successBodyContract (M:=M)) (candidate:M) (s:Store M) {after:M}
 (hs:codedCommandStep (commandCfgCode (modelCantor 0 candidate+1) s) after) :
 nativeReaches (commandState 25 candidate 0 0 s) (liftState (candidate+1) after) := by
 obtain ⟨c,tail,old,out,hb,rfl,he⟩:=hs
 have hp:=congrArg modelUnpairLeft hb
 have hv:=congrArg modelUnpairRight hb
 simp only [commandCfgCode,modelUnpairLeft_pair,modelUnpairRight_pair] at hp hv
 have hn:commandCode c tail=modelCantor 0 candidate:=(add_right_cancel hp).symm
 have hstore:s=old:=storeCode_injective hv
 subst old
 obtain ⟨rfl,rfl⟩:=commandCode_eq_shift hn
 rw [liftState_cfg]
 exact nativeReaches_trans (fresh_fetch_shift _ s) (hc .shift _ _ s out he)
end ZF192Support.NativeCommands
