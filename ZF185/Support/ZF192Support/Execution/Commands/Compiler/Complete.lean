module
public import ZF192Support.Execution.Commands.Compiler.ModusPonens
public import ZF192Support.Execution.Commands.Scheduler.Coverage
public import ZF192Support.Execution.Commands.Scheduler.CandidateBoundary
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.ModelCommands
open ZF192Support.Internal (imp mem eqc all)
open ZF192Support.Halting (cAxiom cRule)
open ZFR.ArithmeticRepresentation ModelOperationalConcat
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem ctrace_compiler (p:M) (h:modelTrace cRule p) : compilerInvariant p :=
 compilerInvariant_of_closures modelCAxiom_compilable modelMP_compilable modelGen_compilable p h
/-- An internal C-trace containing the falsity code `1` makes `1` compilable. -/
theorem refutation_compilable (p:M) (hp:modelTrace cRule p) (h1:modelMember 1 p) :
 compilable (1:M) := ctrace_compiler p hp 1 h1
/-- A single internally coded AX-first program halts from EVERY retained
store when entered at its live pointer; the program itself may be nonstandard. -/
theorem literalCRefutation_program (h:compilable (1:M)) :
 ∃candidate:M,2≤candidate ∧ ∀s:Store M,∃hist:M,
 runHistory (commandCfgCode (candidate+1) s) hist ∧ haltAt (modelListHead hist) := by
 obtain ⟨word,hw⟩ := h
 let stop:=commandCode (Command.shift (M:=M)) 0+1
 let body:=programAppend word stop
 let rest:=macroPointer (List.replicate 8 (Command.shift (M:=M))++[.mp 0]) body
 let candidate:=commandCode (.ax 0 0 0) rest
 refine ⟨candidate,ax_candidate_bound _ _ _ _,?_⟩
 intro s
 let initial:=commandCfgCode (candidate+1) s
 have hstart:modelListHead (modelListCons initial 0)=commandCfgCode (macroPointer modelPUSH body) s := by
  rw [modelListHead_cons]; rfl
 obtain ⟨phist,hpr,hpo⟩ := macro_history modelPUSH body s initial (modelListCons initial 0)
  (runHistory_singleton _) hstart
 have hphead:modelListHead phist=commandCfgCode body ⟨0,modelCantor s.t s.w,0,0⟩ := by
  cases s; simpa only [push_eval] using hpo
 obtain ⟨hist,hr,ho⟩ := hw 0 (modelCantor s.t s.w)
 obtain ⟨hreb,hend⟩ := rebase_run_result word stop ⟨0,modelCantor s.t s.w,0,0⟩
  ⟨1,modelCantor s.t s.w,0,0⟩ hist hr ho
 obtain ⟨joined,hjr,hjh⟩ := command_history_concat _ _ _ phist hreb hpr hphead
 refine ⟨joined,hjr,?_⟩
 rw [hjh]
 rcases hend with hh|he
 · exact hh
 · rw [he]
   exact ⟨0,⟨1,modelCantor s.t s.w,0,0⟩,rfl,by simp⟩
/-- N7: fresh candidate `candidate+1` first executes one SHIFT (halting at once if t+h=1)
and then enters the AX-first program at its live pointer, from the shifted store. -/
theorem literalCRefutation_uniform_candidate (h:compilable (1:M)) :
 ∃n:M,3≤n ∧ ∀s:Store M,∃hist:M,
 runHistory (candidateEntry n s) hist ∧ haltAt (modelListHead hist) := by
 obtain ⟨candidate,hbound,huniform⟩ := literalCRefutation_program h
 refine ⟨candidate+1,?_,?_⟩
 · have h3:(3:M)=2+1 := by norm_num
   rw [h3]; exact add_le_add hbound le_rfl
 intro s
 let initial:=candidateEntry (candidate+1) s
 have hinit:initial=commandCfgCode (commandCode (Command.shift (M:=M)) (candidate+1)+1) s := rfl
 by_cases hsh:s.t+s.h=1
 · refine ⟨modelListCons initial 0,runHistory_singleton initial,?_⟩
   rw [modelListHead_cons]
   exact ⟨candidate+1,s,hinit,hsh⟩
 · have hev:modelCommandEval (Command.shift (M:=M)) s=
     some ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩ := by
    simp only [modelCommandEval,if_neg hsh]
   have hstep:codedCommandStep initial
     (commandCfgCode (candidate+1) ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩) := by
    rw [hinit]; exact codedCommandStep_of_eval _ _ s _ hev
   obtain ⟨hist,hr,hh⟩ := huniform ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩
   have he:runHistory initial (modelListCons
     (commandCfgCode (candidate+1) ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩) (modelListCons initial 0)) :=
    runHistory_extend (runHistory_singleton initial) (by rw [modelListHead_cons]; exact hstep)
   obtain ⟨joined,hjr,hjh⟩ := command_history_concat initial _ hist _ hr he (modelListHead_cons _ _)
   exact ⟨joined,hjr,by rw [hjh]; exact hh⟩
/-- A compilable falsity code reaches a halting candidate in the retained-store summary
scheduler starting at 3. Native/physical simulation is a separate obligation. -/
theorem literalCRefutation_summary_halts (h:compilable (1:M)) (store:M) :
 ModelScheduler.halts (modelCantor (3:M) store) := by
 obtain ⟨candidate,hbound,huniform⟩ := literalCRefutation_uniform_candidate h
 obtain ⟨offset, rfl⟩ := le_iff_exists_add.mp hbound
 apply ModelScheduler.uniform_candidate_covered (3:M) offset store
 intro s
 obtain ⟨hist,hr,hh⟩ := huniform (storeDecode s)
 refine ⟨3+offset,s,hist,?_,?_,hh⟩
 · rfl
 · simpa only [candidateEntry,commandCfgCode,ModelScheduler.storeCode_decode] using hr
end ZF192Support.ModelCommands
