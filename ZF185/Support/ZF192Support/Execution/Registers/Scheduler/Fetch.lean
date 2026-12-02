module
public import ZF192Support.Execution.Registers.Scheduler.FetchLoops
@[expose] public section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeFetch
open ZF192Support.NativeSource ZFR.ArithmeticRepresentation ZF192Support.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma fetchPrefix_positive (ρ:Nat→M) (n l:M) : nativeReaches (fetchState ρ 25 n (l+1) 0) (fetchState ρ 34 n l 0) :=
 nativeReaches_trans (nativeReaches_step (fetch_step25_dec ρ n l 0)) (nativeReaches_step (fetch_step26_jump ρ n l 0))
/-- N7 fresh prefix: the counter is copied into logical R7 (source register 5); the residual stays 0. -/
lemma fetchPrefix_fresh (ρ:Nat→M) (n:M) : nativeReaches (fetchState ρ 25 n 0 0) (fetchState (setY ρ (ρ 5+n)) 34 (n+1) 0 0) := by
 have hd:=drain_terminates ρ n 0 (ρ 5) 0
 rw [setY_self] at hd
 change nativeReaches _ (fetchState (setY ρ (ρ 5+n)) 31 0 0 (0+n)) at hd
 rw [zero_add] at hd
 have hr:=restore_terminates (setY ρ (ρ 5+n)) n 0 0
 change nativeReaches _ (fetchState (setY ρ (ρ 5+n)) 34 (0+n+1) 0 0) at hr
 rw [zero_add] at hr
 exact nativeReaches_trans (nativeReaches_step (fetch_step25_zero ρ n 0 0)) (nativeReaches_trans hd hr)
noncomputable def cleanFrame (ρ:Nat→M) : Nat→M := fun i=>if i=4 ∨ i=5 then 0 else ρ i
noncomputable def fetchStart (ρ:Nat→M) (n l:M) := fetchState (cleanFrame ρ) 25 n l 0
noncomputable def fetchSelected (ρ:Nat→M) (n seed:M) : NativeSource.State M :=
 ⟨48,![ρ 0,modelUnpairRight seed,ρ 2,ρ 3,modelUnpairLeft seed,0,n,ρ 7,0]⟩
lemma fetch_decode (ρ:Nat→M) (n seed:M) :
 nativeReaches (fetchState (cleanFrame ρ) 34 n seed 0) (fetchSelected ρ n seed) := by
 let frame:Nat→M:=fun i=>if i=6 then n else cleanFrame ρ i
 have ht:=ResidualSource.native_unpair frame seed
 simpa [ResidualSource.unpairState,fetchSelected,fetchState,frame,cleanFrame] using ht
/-- N7: with an exhausted residual the decoder sees seed 0 and the copied candidate in R7,
which is the same selected state as decoding `cantor 0 n` (SHIFT, then residual `n`). -/
lemma fetch_decode_fresh (ρ:Nat→M) (n:M) :
 nativeReaches (fetchState (setY (cleanFrame ρ) n) 34 (n+1) 0 0) (fetchSelected ρ (n+1) (modelCantor 0 n)) := by
 let frame:Nat→M:=fun i=>if i=6 then n+1 else cleanFrame ρ i
 have ht:=ResidualSource.native_unpair_y frame n
 have hs:fetchState (setY (cleanFrame ρ) n) 34 (n+1) 0 0=ResidualSource.unpairState frame 34 0 0 0 n := by
  unfold fetchState ResidualSource.unpairState
  congr 1
  all_goals
    funext j
    rcases j with ⟨j,hj⟩
    have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [frame,setY,cleanFrame]
 have he:fetchSelected ρ (n+1) (modelCantor 0 n)=ResidualSource.unpairState frame 48 n 0 0 0 := by
  unfold fetchSelected ResidualSource.unpairState
  congr 1
  all_goals
    funext j
    rcases j with ⟨j,hj⟩
    have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [frame,cleanFrame,modelUnpairLeft_pair,modelUnpairRight_pair]
 rw [hs,he]; exact ht
lemma native_fetch_fresh (ρ:Nat→M) (n:M) : nativeReaches (fetchStart ρ n 0) (fetchSelected ρ (n+1) (modelCantor 0 n)) := by
 have hp:=fetchPrefix_fresh (cleanFrame ρ) n
 have h5:cleanFrame ρ 5=0 := by simp [cleanFrame]
 rw [h5,zero_add] at hp
 exact nativeReaches_trans hp (fetch_decode_fresh ρ n)
lemma native_fetch_positive (ρ:Nat→M) (n l:M) : nativeReaches (fetchStart ρ n (l+1)) (fetchSelected ρ n l) :=
 nativeReaches_trans (fetchPrefix_positive (cleanFrame ρ) n l) (fetch_decode ρ n l)
/-- Native fresh/residual fetch (N7): a fresh candidate n selects seed `cantor 0 n`
(SHIFT with residual n); a positive residual l+1 selects seed l. All retained command registers unchanged. -/
theorem native_fetch (ρ:Nat→M) (n l:M) : nativeReaches (fetchStart ρ n l)
 (fetchSelected ρ (if l=0 then n+1 else n) (if l=0 then modelCantor 0 n else modelPredecessor l)) := by
 by_cases hl:l=0
 · subst l
   simpa only [ite_true] using native_fetch_fresh ρ n
 · obtain ⟨p,hp⟩:=eq_succ_of_pos (pos_iff_ne_zero.mpr hl)
   subst l
   simpa only [if_neg hl,modelPredecessor_succ] using native_fetch_positive ρ n p
end ZF192Support.NativeFetch
