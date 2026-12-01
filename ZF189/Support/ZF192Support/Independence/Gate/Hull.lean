module
public import ZF192Support.Independence.Gate.Derivation
public import ZF192Support.Independence.Interpretation.MarkedQuotient
@[expose] public section
/-! # Pointed hulls in models of the companion theory -/
namespace ZF192Support.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.Entailment
open ZF192Support.GateModel ZF192Support.Independence

instance eq_weaker_U : (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) ⪯ theoryU :=
  WeakerThan.ofAxm! fun {_} hσ => U_proves_eq hσ

/-- `U` proves the gate sentences. -/
theorem U_gate (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 2)) : theoryU ⊢ gateSent k φ :=
  U_of_cprov (gate_D (V := ℕ) k φ)

section Hull
variable {W : Type*} [SetStructure W]

/-- Unpointed Scott hull started at domain element `u`. -/
def IsUnpointedHull (R : W → W → Prop) (u C : W) : Prop :=
  ((∃ v, R u v) → ∃ w ∈ C, R u w) ∧
    ∀ z ∈ C, (∃ p, R p z) ∧ ∀ u', u' ⊆ z → (∃ v, R u' v) → ∃ w ∈ C, R u' w

lemma unpointedHull_of_semG {R : W → W → Prop} {u v : W}
    (h : semG (fun x y => ¬ R x y) (gateGF () () ()) ![u, v]) :
    ∃ C, IsUnpointedHull R u C := by
  simp only [semG, gateGF] at h
  by_contra hne
  refine h fun C hreq hclos => hne ⟨C, fun ⟨v0, hv0⟩ => ?_, fun z hz => ?_⟩
  · by_contra hnone
    push Not at hnone
    exact hreq v0 (fun w hw hR => hnone w hw hR) hv0
  · refine ⟨?_, fun u' hu' ⟨v', hv'⟩ => ?_⟩
    · by_contra hnop
      push Not at hnop
      exact hclos z (fun p _ => hnop p) hz
    · by_contra hnone
      push Not at hnone
      exact hclos z (fun p hstep => by
        have hreq' := hstep u' (fun x hx => hu' x hx)
        exact False.elim (hreq' v' (fun w hw hR => hnone w hw hR) hv')) hz

variable [Nonempty W] [W↓[ℒₛₑₜ] ⊧* theoryU]

/-- In a model of `U`, relations defined with parameters have unpointed hulls. -/
lemma unpointedHull_of_U (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 2)) (ps : Fin k → W) (u : W) :
    ∃ C, IsUnpointedHull (fun D H => φ.Eval (D :> H :> ps) Empty.elim) u C := by
  have h := models_of_provable (inferInstance : W↓[ℒₛₑₜ] ⊧* theoryU) (U_gate k (∼φ))
  simp only [models_iff, gateSent, Semiformula.eval_allClosure] at h
  have hs := (eval_toFound k (∼φ) ps (gateGF () () ()) (u :> u :> ps) ![u, u]
    (fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rw [Subsingleton.elim i 0]; rfl)
    (fun l => by
      rw [show (⟨2 + l, by omega⟩ : Fin (k + 2)) = (⟨l, l.2⟩ : Fin k).succ.succ from
        Fin.ext (by simp; omega)]
      simp)).mp (h _)
  have hs' : semG (fun x y => ¬ φ.Eval (x :> y :> ps) Empty.elim) (gateGF () () ()) ![u, u] := by
    simpa using hs
  exact unpointedHull_of_semG hs'

end Hull

/-! ## Parameters as bound variables -/

/-- Read free variables below `K` as the bound variables after the two arguments. -/
def bindParams (K : ℕ) : Rew ℒₛₑₜ ℕ 2 Empty (K + 2) :=
  Rew.bind (fun i => #(Fin.castLE (by omega) i))
    (fun x => if h : x < K then #⟨x + 2, by omega⟩ else #0)

lemma eval_bindParams {M : Type*} [SetStructure M] {K : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ 2)
    (f : ℕ → M) (hK : ∀ x, ψ.FVar? x → x < K) (D H : M) :
    (bindParams K ▹ ψ).Eval (D :> H :> fun l : Fin K => f l) Empty.elim ↔ ψ.Eval ![D, H] f := by
  rw [Semiformula.eval_rew]
  have e1 : (Semiterm.val (L := ℒₛₑₜ) (D :> H :> fun l : Fin K => f l) Empty.elim ∘
      ⇑(bindParams K) ∘ Semiterm.bvar) = ![D, H] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Subsingleton.elim i 0]; rfl
  rw [e1]
  refine Semiformula.eval_iff_of_funEqOn ψ fun x hx => ?_
  have hx' := hK x hx
  simp only [Function.comp_apply, bindParams, Rew.bind_fvar, hx', dite_true, Semiterm.val_bvar]
  rw [show (⟨x + 2, by omega⟩ : Fin (K + 2)) = (⟨x, hx'⟩ : Fin K).succ.succ from
    Fin.ext (by simp)]
  simp

/-! ## Hulls in the quotient -/

private lemma unpointed_of_definable {W : Type} [SetStructure W] [Nonempty W]
    [W↓[ℒₛₑₜ] ⊧* theoryU] (R : W → W → Prop) (hR : ℒₛₑₜ-relation R) (u : W) :
    ∃ C, IsUnpointedHull R u C := by
  classical
  letI : Inhabited W := ⟨Classical.choice (inferInstance : Nonempty W)⟩
  obtain ⟨φ, hφ⟩ := hR.definable
  let ψ := Rew.rewriteMap φ.idxOfFVar ▹ φ
  let f := φ.enumerateFVar
  have hψ : ∀ a, ψ.Eval a f ↔ R (a 0) (a 1) := fun a => by
    rw [Semiformula.eval_rewriteMap, Semiformula.eval_enumerateFVar_idxOfFVar_eq_id]
    exact hφ a
  let K := ψ.fvSup
  let φ' : Semisentence ℒₛₑₜ (K + 2) := bindParams K ▹ ψ
  have hφ' : (fun D H => φ'.Eval (D :> H :> fun l : Fin K => f l) Empty.elim) = R := by
    funext D H
    apply propext
    rw [eval_bindParams ψ f (fun x hx => Semiformula.lt_fvSup_of_fvar? hx), hψ]; rfl
  rw [← hφ']
  exact unpointedHull_of_U K φ' (fun l => f l) u

/-- Every unpointed-hull model automatically has pointed hulls via 1-point overriding at `u₀`. -/
private theorem hulls_of_U {W : Type} [SetStructure W] [Nonempty W]
    [W↓[ℒₛₑₜ] ⊧* theoryU] : GateHull W := by
  refine ⟨fun R hR u₀ v₀ => ?_⟩
  by_cases h0 : R u₀ v₀
  · let R' : W → W → Prop := fun u v => (u = u₀ ∧ v = v₀) ∨ (u ≠ u₀ ∧ R u v)
    have hR' : ℒₛₑₜ-relation R' := by definability
    obtain ⟨C, hstart, hclosed⟩ := unpointed_of_definable R' hR' u₀
    have hv0C : v₀ ∈ C := by
      obtain ⟨w, hwC, hwR⟩ := hstart ⟨v₀, Or.inl ⟨rfl, rfl⟩⟩
      rcases hwR with ⟨_, rfl⟩ | ⟨hne, _⟩
      · exact hwC
      · exact absurd rfl hne
    refine ⟨C, fun _ => hv0C, fun z hz => ?_⟩
    obtain ⟨⟨p, hp⟩, hcover⟩ := hclosed z hz
    refine ⟨?_, fun u hu ⟨v, hv⟩ => ?_⟩
    · rcases hp with ⟨rfl, rfl⟩ | ⟨_, hpR⟩
      · exact ⟨p, h0⟩
      · exact ⟨p, hpR⟩
    · by_cases hu0 : u = u₀
      · exact ⟨v₀, hv0C, hu0.symm ▸ h0⟩
      · obtain ⟨w, hwC, hwR⟩ := hcover u hu ⟨v, Or.inr ⟨hu0, hv⟩⟩
        rcases hwR with ⟨heq, _⟩ | ⟨_, hwR⟩
        · exact absurd heq hu0
        · exact ⟨w, hwC, hwR⟩
  · obtain ⟨C, _, hclosed⟩ := unpointed_of_definable (fun _ _ : W => False) (by definability) u₀
    exact ⟨C, fun hr => absurd hr h0, fun z hz => False.elim ((hclosed z hz).1.elim fun _ h => h)⟩

/-- Models of `U` carry pointed hulls on their indiscernibility quotient. -/
theorem gateHull_of_U {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* theoryU] :
    GateHull (NQ (fun x y : W => x ∈ y)) :=
  gateHull_of_ambient hulls_of_U

/-- Models of `U` have an object with no members. -/
lemma empty_of_U {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* theoryU] :
    ∃ e : W, ∀ y, y ∉ e := by
  have := gateHull_of_U (W := W)
  obtain ⟨E, hE⟩ := exists_isEmpty (V := NQ (fun x y : W => x ∈ y))
  obtain ⟨e, rfl⟩ := cls_surj _ E
  exact ⟨e, fun y hy => hE (cls _ y) hy⟩

end ZF192Support.Halting
