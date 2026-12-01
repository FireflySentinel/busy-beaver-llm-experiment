module
public import ZF192Support.Calculus.Generic.System
@[expose] public section
/-! # Equality in the machine's calculus

The heads transport membership forward along primitive equality only. The
negative-matrix unpointed gate gives the backward direction: to show
`a = b → w ∈ b → w ∈ a`, assume `w ∉ a` and take the negative-matrix code
`A := (a = b → w ∈ a)` (so `¬A ↔ a = b ∧ w ∉ a`). Inside `∀A`, splitting on
`allC := ∀a (a ∈ A → A)` produces `∀a (gateBody A β a)` in both branches
(using `h1` in the `allC` branch, and `h3` + `hull_omits_in` in the `¬allC`
branch); commuting `∀A ∀a` via `h2` contradicts `∀a (¬qGate β a A)` and `h5`. -/
namespace ZF192Support.CKernel.Generic

universe u

namespace Codes
variable {X : Type u} (K : Codes X)

/-- The defined equality, binding `z`. -/
def ceq (z a b : X) : X :=
  K.and (K.all z (K.iff (K.mem z a) (K.mem z b))) (K.all z (K.iff (K.mem a z) (K.mem b z)))

/-- The negative-matrix codes whose hulls give backward transport. -/
def relIn (a b w : X) : X := K.imp (K.eq a b) (K.mem w a)
def relOut (a b w : X) : X := K.imp (K.eq a b) (K.mem a w)

def gateAllC (A H : X) : X := K.all H (K.imp (K.mem H A) A)
def gateReqS (A H : X) : X := K.all H (K.imp (K.gateAllC A H) A)
def gateStep (A D H : X) : X :=
  K.all D (K.imp (K.all A (K.imp (K.mem A D) (K.mem A H))) (K.gateReqS A H))
def gateClos (A D H : X) : X :=
  K.all H (K.imp (K.all D (K.imp (K.gateStep A D H) A)) (K.neg (K.mem H A)))

lemma gateBody_eq (A D H : X) :
    K.gateBody A D H = K.imp (K.gateReqS A H) (K.neg (K.gateClos A D H)) := rfl

end Codes

namespace Sys
variable {X : Type u} (S : Sys X)
open Logic

/-- The gate without its vacuity parts. -/
theorem notQGate (a b c : X) (hca : c ≠ a) (hcb : c ≠ b) :
    S.Prov (S.neg (S.qGate a b c)) := by
  have g : S.toLogic.Ctx [] (S.bundle a b c) := .thm (S.gate a b c hca hcb)
  have hq : S.toLogic.Ctx [S.qGate a b c]
      (S.imp (S.eqVac a b c) (S.imp (S.memVac a b c) (S.qGate a b c))) :=
    (Ctx.head.lift _).lift _
  exact (Ctx.mp hq (g.up _)).deduction.empty

/-- From `gateClos A β a`, every member of the hull `A` satisfies `¬A` when `A` is vacuous in `β`. -/
theorem clos_proj (a β A : X) (hA : S.Prov (S.imp A (S.all β A))) :
    S.Prov (S.imp (S.gateClos A β a) (S.all a (S.imp (S.mem a A) (S.neg A)))) := by
  have hstep : S.Prov (S.imp A (S.all β (S.imp (S.gateStep A β a) A))) := by
    have c : S.toLogic.Ctx [A] (S.all β (S.imp (S.gateStep A β a) A)) :=
      .mp (.mp Ctx.head (.thm hA)) (.thm (S.toLogic.liftImp β (S.k A (S.gateStep A β a))))
    exact c.deduction.empty
  refine S.toLogic.liftImp a ?_
  have c : S.toLogic.Ctx [A, S.mem a A,
      S.imp (S.all β (S.imp (S.gateStep A β a) A)) (S.neg (S.mem a A))] S.bot := by
    have h1 : S.toLogic.Ctx [A, S.mem a A,
        S.imp (S.all β (S.imp (S.gateStep A β a) A)) (S.neg (S.mem a A))]
        (S.all β (S.imp (S.gateStep A β a) A)) := .mp Ctx.head (.thm hstep)
    have h2 : S.toLogic.Ctx [A, S.mem a A,
        S.imp (S.all β (S.imp (S.gateStep A β a) A)) (S.neg (S.mem a A))]
        (S.neg (S.mem a A)) := .mp h1 ((Ctx.head.up _).up _)
    exact .mp (Ctx.head.up _) h2
  exact c.deduction.deduction.deduction.empty

/-- A member of a hull omitting `w` from all members cannot contain `w`. -/
theorem hull_omits_in (a b w C : X) (hab : a ≠ b) (haw : a ≠ w) (haC : a ≠ C) :
    S.Prov (S.imp (S.all a (S.imp (S.mem a C) (S.neg (S.mem w a))))
      (S.imp (S.mem b C) (S.imp (S.mem w b) S.bot))) := by
  have t : S.Prov (S.imp (S.mem b C) (S.imp (S.mem w b)
      (S.imp (S.imp (S.mem a C) (S.neg (S.mem w a))) (S.imp (S.eq b a) S.bot)))) := by
    have c : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem w a)), S.mem w b,
        S.mem b C] S.bot := by
      have h1 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem w a)), S.mem w b,
          S.mem b C] (S.mem a C) := .mp Ctx.head (.mp (((Ctx.head.up _).up _).up _) (.thm (S.h3 b C a)))
      have h2 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem w a)), S.mem w b,
          S.mem b C] (S.mem w a) := .mp ((Ctx.head.up _).up _) (.mp Ctx.head (.thm (S.h4 b a w)))
      exact .mp h2 (.mp h1 (Ctx.head.up _))
    exact c.deduction.deduction.deduction.deduction.empty
  have c : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
      S.bot := by
    have g : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
        _ := .thm (S.gen a t)
    have v1 : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
        (S.all a (S.mem b C)) := .mp (Ctx.head.up _) (.thm (S.memVacuity b C a hab haC))
    have v2 : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
        (S.all a (S.mem w b)) := .mp Ctx.head (.thm (S.memVacuity w b a haw hab))
    have g3 := Ctx.forallMp a ((Ctx.head.up _).up _) (Ctx.forallMp a v2 (Ctx.forallMp a v1 g))
    exact Ctx.existsElim a (S.toLogic.botVacuity a) g3 (.thm (S.h5 a b))
  exact c.deduction.deduction.deduction.empty

/-- A member of a hull whose members are all outside `w` is not in `w`. -/
theorem hull_omits_out (a b w C : X) (hab : a ≠ b) (haw : a ≠ w) (haC : a ≠ C) :
    S.Prov (S.imp (S.all a (S.imp (S.mem a C) (S.neg (S.mem a w))))
      (S.imp (S.mem b C) (S.imp (S.mem b w) S.bot))) := by
  have t : S.Prov (S.imp (S.mem b C) (S.imp (S.mem b w)
      (S.imp (S.imp (S.mem a C) (S.neg (S.mem a w))) (S.imp (S.eq b a) S.bot)))) := by
    have c : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem a w)), S.mem b w,
        S.mem b C] S.bot := by
      have h1 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem a w)), S.mem b w,
          S.mem b C] (S.mem a C) := .mp Ctx.head (.mp (((Ctx.head.up _).up _).up _) (.thm (S.h3 b C a)))
      have h2 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem a w)), S.mem b w,
          S.mem b C] (S.mem a w) := .mp Ctx.head (.mp ((Ctx.head.up _).up _) (.thm (S.h3 b w a)))
      exact .mp h2 (.mp h1 (Ctx.head.up _))
    exact c.deduction.deduction.deduction.deduction.empty
  have c : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
      S.bot := by
    have g : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
        _ := .thm (S.gen a t)
    have v1 : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
        (S.all a (S.mem b C)) := .mp (Ctx.head.up _) (.thm (S.memVacuity b C a hab haC))
    have v2 : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
        (S.all a (S.mem b w)) := .mp Ctx.head (.thm (S.memVacuity b w a hab haw))
    have g3 := Ctx.forallMp a ((Ctx.head.up _).up _) (Ctx.forallMp a v2 (Ctx.forallMp a v1 g))
    exact Ctx.existsElim a (S.toLogic.botVacuity a) g3 (.thm (S.h5 a b))
  exact c.deduction.deduction.deduction.empty

/-- Helper: from `¬(A := (a = b → P))` and `allC`, derive `∀a (gateBody A β a)`. -/
private theorem case_allC {a β A : X} {Γ : List X}
    (hallC : S.toLogic.Ctx Γ (S.gateAllC A a))
    (hnA : S.toLogic.Ctx Γ (S.neg A)) :
    S.toLogic.Ctx Γ (S.all a (S.gateBody A β a)) := by
  have hnImp : S.toLogic.Ctx Γ (S.neg (S.imp (S.gateAllC A a) A)) := by
    have c : S.toLogic.Ctx (S.imp (S.gateAllC A a) A :: Γ) S.bot :=
      .mp (.mp (hallC.up _) Ctx.head) (hnA.up _)
    exact c.deduction
  have h1c : S.toLogic.Ctx Γ (S.all a (S.neg (S.gateReqS A a))) := by
    have hcontra := S.mp (S.h1 a (S.imp (S.gateAllC A a) A))
      (S.toLogic.contraposition (S.ex a (S.gateReqS A a)) (S.imp (S.gateAllC A a) A))
    exact (Ctx.mp hnImp (.thm hcontra)).dne
  have hlift : S.Prov (S.imp (S.neg (S.gateReqS A a)) (S.gateBody A β a)) := by
    rw [Codes.gateBody_eq]
    have c : S.toLogic.Ctx [S.gateReqS A a, S.neg (S.gateReqS A a)] (S.neg (S.gateClos A β a)) :=
      (Ctx.mp Ctx.head (Ctx.head.up _)).explosion _
    exact c.deduction.deduction.empty
  exact .mp h1c (.thm (S.toLogic.liftImp a hlift))

/-- Helper: from `¬allC` where `A = (a = b → P)`, extract `b ∈ A`. -/
private theorem mem_of_not_allC {a b P : X} {Γ : List X}
    (hab : a ≠ b) (hAa : S.imp (S.eq a b) P ≠ a)
    (hnAllC : S.toLogic.Ctx Γ (S.neg (S.gateAllC (S.imp (S.eq a b) P) a))) :
    S.toLogic.Ctx Γ (S.mem b (S.imp (S.eq a b) P)) := by
  set A := S.imp (S.eq a b) P
  refine Ctx.byContra ?_
  have hnb : S.toLogic.Ctx (S.neg (S.mem b A) :: Γ) (S.all a (S.neg (S.mem b A))) :=
    .mp Ctx.head (.thm (S.toLogic.negationVacuity a _ (S.memVacuity b A a hab hAa.symm)))
  have step : S.Prov (S.imp (S.neg (S.mem b A)) (S.imp (S.mem a A) A)) := by
    have c : S.toLogic.Ctx [S.eq a b, S.mem a A, S.neg (S.mem b A)] P :=
      (Ctx.mp (.mp Ctx.head (.mp (Ctx.head.up _) (.thm (S.h3 a A b))))
        ((Ctx.head.up _).up _)).explosion P
    exact c.deduction.deduction.deduction.empty
  have hallC : S.toLogic.Ctx (S.neg (S.mem b A) :: Γ) (S.gateAllC A a) :=
    .mp hnb (.thm (S.toLogic.liftImp a step))
  exact .mp hallC (hnAllC.up _)

/-- Helper: from `∀a (gateBody A β a)` in a context vacuous in `A`, derive `⊥`. -/
private theorem absurd_of_all_gateBody {a b β A : X} {Γ : List X}
    (hAa : A ≠ a) (hAβ : A ≠ β)
    (hvac : ∀ h, h ∈ Γ → S.Prov (S.imp h (S.all A h)))
    (hbody : S.toLogic.Ctx Γ (S.all a (S.gateBody A β a))) :
    S.toLogic.Ctx Γ S.bot := by
  have h1 : S.toLogic.Ctx Γ (S.all A (S.all a (S.gateBody A β a))) :=
    hbody.generalize A hvac
  have h2 : S.toLogic.Ctx Γ (S.all a (S.qGate β a A)) :=
    .mp h1 (.thm (S.h2 A a (S.gateBody A β a)))
  have h3 : S.toLogic.Ctx Γ (S.all a (S.neg (S.qGate β a A))) :=
    .thm (S.gen a (S.notQGate β a A hAβ hAa))
  have hbot : S.toLogic.Ctx Γ (S.all a S.bot) := h2.forallMp a h3
  have himp : S.toLogic.Ctx Γ (S.all a (S.imp (S.eq b a) S.bot)) :=
    .mp hbot (.thm (S.toLogic.liftImp a (S.k S.bot (S.eq b a))))
  exact Ctx.existsElim a (S.toLogic.botVacuity a) himp (.thm (S.h5 a b))

lemma relIn_vac {a b w β : X} (hw : β ≠ w) (ha : β ≠ a) (hb : β ≠ b) :
    S.Prov (S.imp (S.relIn a b w) (S.all β (S.relIn a b w))) :=
  S.toLogic.implicationVacuity β _ _ (S.eqVacuity a b β ha hb) (S.memVacuity w a β hw ha)

lemma relOut_vac {a b w β : X} (hw : β ≠ w) (ha : β ≠ a) (hb : β ≠ b) :
    S.Prov (S.imp (S.relOut a b w) (S.all β (S.relOut a b w))) :=
  S.toLogic.implicationVacuity β _ _ (S.eqVacuity a b β ha hb) (S.memVacuity a w β ha hw)

/-- Backward transport into a member position. -/
theorem backIn (a b w β : X) (hab : a ≠ b) (haw : a ≠ w)
    (hca : S.relIn a b w ≠ a) (hcb : S.relIn a b w ≠ b) (hcw : S.relIn a b w ≠ w)
    (hcβ : S.relIn a b w ≠ β) (hβa : β ≠ a) (hβb : β ≠ b) (hβw : β ≠ w) :
    S.Prov (S.imp (S.eq a b) (S.imp (S.mem w b) (S.mem w a))) := by
  set A := S.relIn a b w
  set Γ : List X := [S.neg (S.mem w a), S.mem w b, S.eq a b]
  have hbody : S.toLogic.Ctx Γ (S.all a (S.gateBody A β a)) := by
    refine Ctx.byCases (S.gateAllC A a) ?_ ?_
    · have hnA : S.toLogic.Ctx (S.gateAllC A a :: Γ) (S.neg A) := by
        have c : S.toLogic.Ctx (A :: S.gateAllC A a :: Γ) S.bot :=
          .mp (.mp (.hyp (by simp [Γ])) Ctx.head) (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact c.deduction
      exact S.case_allC Ctx.head hnA
    · have hbA : S.toLogic.Ctx (S.neg (S.gateAllC A a) :: Γ) (S.mem b A) :=
        S.mem_of_not_allC hab hca Ctx.head
      have hnclos : S.toLogic.Ctx [S.mem w b, S.mem b A] (S.neg (S.gateClos A β a)) := by
        have hproj : S.Prov (S.imp (S.gateClos A β a) (S.all a (S.imp (S.mem a A) (S.neg (S.mem w a))))) := by
          have p1 := S.clos_proj a β A (S.relIn_vac hβw hβa hβb)
          have p2 : S.Prov (S.imp (S.imp (S.mem a A) (S.neg A)) (S.imp (S.mem a A) (S.neg (S.mem w a)))) := by
            have c : S.toLogic.Ctx [S.mem w a, S.mem a A, S.imp (S.mem a A) (S.neg A)] S.bot :=
              .mp (Ctx.head.lift (S.eq a b)) (.mp (Ctx.head.up _) ((Ctx.head.up _).up _))
            exact c.deduction.deduction.deduction.empty
          have c : S.toLogic.Ctx [S.gateClos A β a] (S.all a (S.imp (S.mem a A) (S.neg (S.mem w a)))) :=
            .mp (.mp Ctx.head (.thm p1)) (.thm (S.toLogic.liftImp a p2))
          exact c.deduction.empty
        have c : S.toLogic.Ctx [S.gateClos A β a, S.mem w b, S.mem b A] S.bot :=
          .mp (Ctx.head.up _) (.mp ((Ctx.head.up _).up _)
            (.mp (.mp Ctx.head (.thm hproj)) (.thm (S.hull_omits_in a b w A hab haw hca.symm))))
        exact c.deduction
      have hallnclos : S.toLogic.Ctx [S.mem w b, S.mem b A] (S.all a (S.neg (S.gateClos A β a))) :=
        hnclos.generalize a fun h hh => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl
          · exact S.memVacuity w b a haw hab
          · exact S.memVacuity b A a hab hca.symm
      have hallgb : S.toLogic.Ctx [S.mem w b, S.mem b A] (S.all a (S.gateBody A β a)) := by
        have hk : S.Prov (S.imp (S.neg (S.gateClos A β a)) (S.gateBody A β a)) := by
          rw [Codes.gateBody_eq]; exact S.k _ _
        exact .mp hallnclos (.thm (S.toLogic.liftImp a hk))
      exact hallgb.cut fun h hh => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · exact .hyp (by simp [Γ])
        · exact hbA
  have hbot : S.toLogic.Ctx Γ S.bot := S.absurd_of_all_gateBody (b := b) hca hcβ (fun h hh => by
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact S.toLogic.negationVacuity A _ (S.memVacuity w a A hcw hca)
    · exact S.memVacuity w b A hcw hcb
    · exact S.eqVacuity a b A hca hcb) hbody
  exact (Ctx.byContra hbot).deduction.deduction.empty

/-- Backward transport out of a member position. -/
theorem backOut (a b w β : X) (hab : a ≠ b) (haw : a ≠ w)
    (hca : S.relOut a b w ≠ a) (hcb : S.relOut a b w ≠ b) (hcw : S.relOut a b w ≠ w)
    (hcβ : S.relOut a b w ≠ β) (hβa : β ≠ a) (hβb : β ≠ b) (hβw : β ≠ w) :
    S.Prov (S.imp (S.eq a b) (S.imp (S.mem b w) (S.mem a w))) := by
  set A := S.relOut a b w
  set Γ : List X := [S.neg (S.mem a w), S.mem b w, S.eq a b]
  have hbody : S.toLogic.Ctx Γ (S.all a (S.gateBody A β a)) := by
    refine Ctx.byCases (S.gateAllC A a) ?_ ?_
    · have hnA : S.toLogic.Ctx (S.gateAllC A a :: Γ) (S.neg A) := by
        have c : S.toLogic.Ctx (A :: S.gateAllC A a :: Γ) S.bot :=
          .mp (.mp (.hyp (by simp [Γ])) Ctx.head) (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact c.deduction
      exact S.case_allC Ctx.head hnA
    · have hbA : S.toLogic.Ctx (S.neg (S.gateAllC A a) :: Γ) (S.mem b A) :=
        S.mem_of_not_allC hab hca Ctx.head
      have hnclos : S.toLogic.Ctx [S.mem b w, S.mem b A] (S.neg (S.gateClos A β a)) := by
        have hproj : S.Prov (S.imp (S.gateClos A β a) (S.all a (S.imp (S.mem a A) (S.neg (S.mem a w))))) := by
          have p1 := S.clos_proj a β A (S.relOut_vac hβw hβa hβb)
          have p2 : S.Prov (S.imp (S.imp (S.mem a A) (S.neg A)) (S.imp (S.mem a A) (S.neg (S.mem a w)))) := by
            have c : S.toLogic.Ctx [S.mem a w, S.mem a A, S.imp (S.mem a A) (S.neg A)] S.bot :=
              .mp (Ctx.head.lift (S.eq a b)) (.mp (Ctx.head.up _) ((Ctx.head.up _).up _))
            exact c.deduction.deduction.deduction.empty
          have c : S.toLogic.Ctx [S.gateClos A β a] (S.all a (S.imp (S.mem a A) (S.neg (S.mem a w)))) :=
            .mp (.mp Ctx.head (.thm p1)) (.thm (S.toLogic.liftImp a p2))
          exact c.deduction.empty
        have c : S.toLogic.Ctx [S.gateClos A β a, S.mem b w, S.mem b A] S.bot :=
          .mp (Ctx.head.up _) (.mp ((Ctx.head.up _).up _)
            (.mp (.mp Ctx.head (.thm hproj)) (.thm (S.hull_omits_out a b w A hab haw hca.symm))))
        exact c.deduction
      have hallnclos : S.toLogic.Ctx [S.mem b w, S.mem b A] (S.all a (S.neg (S.gateClos A β a))) :=
        hnclos.generalize a fun h hh => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl
          · exact S.memVacuity b w a hab haw
          · exact S.memVacuity b A a hab hca.symm
      have hallgb : S.toLogic.Ctx [S.mem b w, S.mem b A] (S.all a (S.gateBody A β a)) := by
        have hk : S.Prov (S.imp (S.neg (S.gateClos A β a)) (S.gateBody A β a)) := by
          rw [Codes.gateBody_eq]; exact S.k _ _
        exact .mp hallnclos (.thm (S.toLogic.liftImp a hk))
      exact hallgb.cut fun h hh => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · exact .hyp (by simp [Γ])
        · exact hbA
  have hbot : S.toLogic.Ctx Γ S.bot := S.absurd_of_all_gateBody (b := b) hca hcβ (fun h hh => by
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact S.toLogic.negationVacuity A _ (S.memVacuity a w A hca hcw)
    · exact S.memVacuity b w A hcb hcw
    · exact S.eqVacuity a b A hca hcb) hbody
  exact (Ctx.byContra hbot).deduction.deduction.empty

/-! ## The defined equality -/

/-- Primitive equality implies the defined one, given backward transport. -/
theorem eq_ceq {z a b : X} (hza : z ≠ a) (hzb : z ≠ b)
    (hin : S.Prov (S.imp (S.eq a b) (S.imp (S.mem z b) (S.mem z a))))
    (hout : S.Prov (S.imp (S.eq a b) (S.imp (S.mem b z) (S.mem a z)))) :
    S.Prov (S.imp (S.eq a b) (S.ceq z a b)) := by
  have v : ∀ h, h ∈ [S.eq a b] → S.Prov (S.imp h (S.all z h)) := fun h hh => by
    rw [List.mem_singleton.mp hh]; exact S.eqVacuity a b z hza hzb
  have i1 : S.toLogic.Ctx [S.eq a b] (S.iff (S.mem z a) (S.mem z b)) :=
    Ctx.iffIntro (.mp Ctx.head (.mp (Ctx.head.up _) (.thm (S.h4 a b z))))
      (.mp Ctx.head (.mp (Ctx.head.up _) (.thm hin)))
  have i2 : S.toLogic.Ctx [S.eq a b] (S.iff (S.mem a z) (S.mem b z)) :=
    Ctx.iffIntro (.mp (Ctx.head.up _) (.mp Ctx.head (.thm (S.h3 a z b))))
      (.mp Ctx.head (.mp (Ctx.head.up _) (.thm hout)))
  exact (Ctx.andIntro (i1.generalize z v) (i2.generalize z v)).deduction.empty

/-- The defined equality is symmetric. -/
theorem ceq_symm (z a b : X) : S.Prov (S.imp (S.ceq z a b) (S.ceq z b a)) := by
  have sw : ∀ p q : X, S.Prov (S.imp (S.all z (S.iff p q)) (S.all z (S.iff q p))) := fun p q =>
    S.toLogic.liftImp z (Ctx.iffSymm (S := S.toLogic) (Γ := [S.iff p q]) Ctx.head).deduction.empty
  have c : S.toLogic.Ctx [S.ceq z a b] (S.ceq z b a) :=
    Ctx.andIntro (.mp Ctx.head.andLeft (.thm (sw _ _))) (.mp Ctx.head.andRight (.thm (sw _ _)))
  exact c.deduction.empty

/-- The defined equality is transitive. -/
theorem ceq_trans (z a b d : X) :
    S.Prov (S.imp (S.ceq z a b) (S.imp (S.ceq z b d) (S.ceq z a d))) := by
  have tr : ∀ p q r : X, S.Prov (S.imp (S.all z (S.iff p q))
      (S.imp (S.all z (S.iff q r)) (S.all z (S.iff p r)))) := fun p q r => by
    have t : S.Prov (S.imp (S.iff p q) (S.imp (S.iff q r) (S.iff p r))) :=
      (Ctx.iffTrans (S := S.toLogic) (Γ := [S.iff q r, S.iff p q]) (Ctx.head.up _) Ctx.head
        |>.deduction.deduction.empty)
    have c : S.toLogic.Ctx [S.all z (S.iff q r), S.all z (S.iff p q)] (S.all z (S.iff p r)) :=
      Ctx.forallMp z Ctx.head (Ctx.forallMp z (Ctx.head.up _) (.thm (S.gen z t)))
    exact c.deduction.deduction.empty
  have c : S.toLogic.Ctx [S.ceq z b d, S.ceq z a b] (S.ceq z a d) :=
    Ctx.andIntro (.mp (Ctx.head.andLeft) (.mp (Ctx.head.up _).andLeft (.thm (tr _ _ _))))
      (.mp (Ctx.head.andRight) (.mp (Ctx.head.up _).andRight (.thm (tr _ _ _))))
  exact c.deduction.deduction.empty

/-- The defined equality is vacuous in labels other than its arguments and `z`. -/
theorem ceq_vac {z a b c : X} (hz : c ≠ z) (ha : c ≠ a) (hb : c ≠ b) :
    S.Prov (S.imp (S.ceq z a b) (S.all c (S.ceq z a b))) :=
  S.toLogic.andVacuity c _ _
    (S.toLogic.universalVacuity c z _ (S.toLogic.iffVacuity c _ _
      (S.memVacuity z a c hz ha) (S.memVacuity z b c hz hb)))
    (S.toLogic.universalVacuity c z _ (S.toLogic.iffVacuity c _ _
      (S.memVacuity a z c ha hz) (S.memVacuity b z c hb hz)))

/-- The calculus with the defined equality, given backward transport for
distinct labels. -/
def toEqLogic (z : X)
    (hin : ∀ a b w, a ≠ b → a ≠ w → b ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem w b) (S.mem w a))))
    (hout : ∀ a b w, a ≠ b → a ≠ w → b ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem b w) (S.mem a w)))) : EqLogic X where
  toLogic := S.toLogic
  E := S.ceq z
  ok x := x ≠ z
  witness x y hxy hx hy := by
    have h : S.Prov (S.imp (S.eq y x) (S.ceq z y x)) :=
      S.eq_ceq (Ne.symm hy) (Ne.symm hx) (hin y x z hxy.symm hy hx) (hout y x z hxy.symm hy hx)
    exact S.mp (S.h5 x y) (S.toLogic.existsMono x h)
  eVac a b c hca hcb _ _ hc := S.ceq_vac hc hca hcb
  memVac := S.memVacuity
  eSymm a b _ _ := S.ceq_symm z a b
  eTrans a b d _ _ _ := S.ceq_trans z a b d

end Sys

end ZF192Support.CKernel.Generic
