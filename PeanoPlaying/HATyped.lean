import PeanoPlaying.Encode
import PeanoPlaying.HACC

/-!
# Decidability of typing, inside HA

We prove `HA ⊢ ∀c. Typed(c) ∨ ¬Typed(c)`.
-/

namespace Rz
open DSL HA

/-! ## The typing rules with folded pairing and premises -/

namespace DSL
@[simp] def fPF (a b z : T) : F := fun d => HA.Formula.pair (a d) (b d) (z d)
@[simp] def fEF (s t i y : T) : F := fun d => HA.Formula.fe (s d) (t d) (i d) (y d)
@[simp] def letPF (a b : T) (k : T → F) : F := fEx fun p => fAnd (fPF a b p) (k p)
@[simp] def buildF : PT → (T → F) → F
  | .v a, k => k a
  | .n m, k => k (tN m)
  | .s a, k => buildF a fun x => k (tS x)
  | .p a b, k => buildF a fun x => buildF b fun y => letPF x y k
@[simp] def fIsF (x : T) (pt : PT) : F := buildF pt fun y => fEq x y
@[simp] def fPremF (s t i : T) (pt : PT) : F := buildF pt (fEF s t i)
@[simp] def fNot (p : F) : F := fImp p fBot
/-- Derivability by the typing rules. -/
@[simp] def fDerH (f : T) : F := fun d => HA.Formula.der JustTy (f d)
@[simp] def TyH (G a A : PT) : F := buildF (tyP G a A) fDerH
@[simp] def LkH (G k A : PT) : F := buildF (lkP G k A) fDerH
@[simp] def OkH (A : PT) : F := buildF (okP A) fDerH
end DSL

open PT

section Typing
variable (s t i x : T)

def tyRulesF : List F := [
  fEx fun A => fEx fun G => fIsF x (lkP (ps (pp (pv A) (pv G))) (pn 0) (pv A)),
  fEx fun A => fEx fun B => fEx fun G => fEx fun k =>
    fAnd (fIsF x (lkP (ps (pp (pv B) (pv G))) (ps (pv k)) (pv A))) (fPremF s t i (lkP (pv G) (pv k) (pv A))),
  fEx fun G => fEx fun m => fEx fun A =>
    fAnd (fIsF x (tyP (pv G) (pp (pn 0) (pv m)) (pv A))) (fPremF s t i (lkP (pv G) (pv m) (pv A))),
  fEx fun G => fEx fun a => fEx fun b => fEx fun A => fEx fun B =>
    fAnds [fIsF x (tyP (pv G) (pp (pn 1) (pp (pv a) (pv b))) (pv B)),
      fPremF s t i (tyP (pv G) (pv a) (arrP (pv A) (pv B))),
      fPremF s t i (tyP (pv G) (pv b) (pv A))],
  fEx fun G => fEx fun a => fEx fun A => fEx fun B =>
    fAnds [fIsF x (tyP (pv G) (pp (pn 2) (pp (pv A) (pv a))) (arrP (pv A) (pv B))),
      fPremF s t i (tyP (ps (pp (pv A) (pv G))) (pv a) (pv B)),
      fPremF s t i (okP (pv A))],
  fEx fun G => fIsF x (tyP (pv G) (pp (pn 3) (pn 0)) (pn 0)),
  fEx fun G => fEx fun a =>
    fAnd (fIsF x (tyP (pv G) (pp (pn 4) (pv a)) (pn 0))) (fPremF s t i (tyP (pv G) (pv a) (pn 0))),
  fEx fun G => fEx fun z => fEx fun f => fEx fun a => fEx fun A =>
    fAnds [fIsF x (tyP (pv G) (rectP (pv z) (pv f) (pv a)) (pv A)),
      fPremF s t i (tyP (pv G) (pv z) (pv A)),
      fPremF s t i (tyP (pv G) (pv f) (arrP (pn 0) (arrP (pv A) (pv A)))),
      fPremF s t i (tyP (pv G) (pv a) (pn 0))],
  fEx fun G => fEx fun a => fEx fun b => fEx fun A => fEx fun B =>
    fAnds [fIsF x (tyP (pv G) (pp (pn 6) (pp (pv a) (pv b))) (prodP (pv A) (pv B))),
      fPremF s t i (tyP (pv G) (pv a) (pv A)),
      fPremF s t i (tyP (pv G) (pv b) (pv B))],
  fEx fun G => fEx fun a => fEx fun A => fEx fun B =>
    fAnd (fIsF x (tyP (pv G) (pp (pn 7) (pv a)) (pv A))) (fPremF s t i (tyP (pv G) (pv a) (prodP (pv A) (pv B)))),
  fEx fun G => fEx fun a => fEx fun A => fEx fun B =>
    fAnd (fIsF x (tyP (pv G) (pp (pn 8) (pv a)) (pv B))) (fPremF s t i (tyP (pv G) (pv a) (prodP (pv A) (pv B)))),
  fIsF x (okP (pn 0)),
  fEx fun A => fEx fun B =>
    fAnds [fIsF x (okP (arrP (pv A) (pv B))), fPremF s t i (okP (pv A)), fPremF s t i (okP (pv B))],
  fEx fun A => fEx fun B =>
    fAnds [fIsF x (okP (prodP (pv A) (pv B))), fPremF s t i (okP (pv A)), fPremF s t i (okP (pv B))]]

end Typing

def JustTyF : HA.Formula := fOrs (tyRulesF (lv 0) (lv 1) (lv 2) (lv 3)) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem JustTy_eq : JustTy = JustTyF := by
  simp [JustTy, JustTyF, tyRules, tyRulesF, fOrs, fAnds, lv, fP, fBeta, fLt, HA.Formula.pair,
    HA.Formula.fe, HA.Formula.beta, HA.Formula.mod, HA.Formula.lt]

theorem rule_JustTy (s t i x : HA.Tm) :
    HA.Formula.rule JustTy s t i x = JustTyF.subst (HA.ruleσ s t i x) := by
  rw [HA.Formula.rule, JustTy_eq]

set_option maxRecDepth 100000 in
theorem mono_JustTy : HA.monoCheck 0 JustTy = true := by decide

/-- Unfold the DSL into HA syntax. -/
macro "dsl_simp" : tactic => `(tactic| simp only [fEx, fAll, fAnd, fOr, fImp, fEq, fBot, tAdd, tMul,
  tS, tZ, tN, fAnds, fOrs, fPF, fEF, letPF, buildF, fIsF, fPremF, fNot, fDerH, TyH, LkH, OkH,
  tyP, lkP, okP, arrP, prodP, rectP, pv, pn, ps, pp, lv, Nat.reduceSub, Nat.reduceAdd,
  Nat.sub_zero, Nat.zero_sub])

/-- Unfold `rule JustTy` in the goal (and its context). -/
macro "unfold_rule" : tactic => `(tactic| (
  simp only [rule_JustTy, JustTyF, tyRulesF, fEx, fAll, fAnd, fOr, fImp, fEq, fBot, tAdd, tMul,
    tS, tZ, tN, fAnds, fOrs, fPF, fEF, letPF, buildF, fIsF, fPremF, tyP, lkP, okP, arrP, prodP,
    rectP, pv, pn, ps, pp, lv, Nat.reduceSub, Nat.reduceAdd]
  ha_simp
  try simp only [HA.ruleσ]
  try ha_simp))

/-- Try the disjuncts of the goal in turn. -/
syntax "ha_search" : tactic
macro_rules
  | `(tactic| ha_search) => `(tactic| first
    | (ha_auto; done)
    | (apply HA.Proves.orI₁; ha_search)
    | (apply HA.Proves.orI₂; ha_search))

/-- Inversion of a derivation in the context. -/
macro "inv_tac" : tactic => `(tactic| (
  ha_split
  ha_inv
  ha_split
  unfold_rule
  ha_split
  all_goals first
    | ha_cc
    | (ha_chain
       all_goals ha_search)))

/-! ## Inversion -/

theorem lk_inv : [] ⊢ₕ (∀ₕ G k A,
    LkH (pv G) (pv k) (pv A) →ₕ
    (∃ₕ B G', fAnds [fIsF G (ps (pp (pv B) (pv G'))), k =ₕ tZ, A =ₕ B]) ∨ₕ
    ∃ₕ B G' k', fAnds [fIsF G (ps (pp (pv B) (pv G'))), k =ₕ tS k', LkH (pv G') (pv k') (pv A)]) 0 := by
  dsl_simp
  apply HA.Proves.allI; apply HA.Proves.allI; apply HA.Proves.allI; apply HA.Proves.impI; ha_simp
  inv_tac

/-- Introduction of a fact by a rule. -/
macro "intro_tac" : tactic => `(tactic| (
  ha_split
  ha_build mono_JustTy
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_rule
    ha_search)))

theorem lk_intro0 : [] ⊢ₕ (∀ₕ G B G',
    fIsF G (ps (pp (pv B) (pv G'))) →ₕ LkH (pv G) (pn 0) (pv B)) 0 := by
  dsl_simp
  repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
  try ha_simp
  intro_tac

theorem lk_intro1 : [] ⊢ₕ (∀ₕ G B G' k A,
    fIsF G (ps (pp (pv B) (pv G'))) →ₕ LkH (pv G') (pv k) (pv A) →ₕ LkH (pv G) (ps (pv k)) (pv A)) 0 := by
  dsl_simp
  repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
  try ha_simp
  intro_tac

macro "ha_intros" : tactic => `(tactic| (
  repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
  try ha_simp))

macro "inv_proof" : tactic => `(tactic| (dsl_simp; ha_intros; inv_tac))
macro "intro_proof" : tactic => `(tactic| (dsl_simp; ha_intros; intro_tac))

/-- Nine successors. -/
@[simp] def ps9 (h : PT) : PT := ps (ps (ps (ps (ps (ps (ps (ps (ps h))))))))

section TyInv
open PT

theorem ty_inv_var : [] ⊢ₕ (∀ₕ G a m B,
    fIsF a (pp (pn 0) (pv m)) →ₕ TyH (pv G) (pv a) (pv B) →ₕ LkH (pv G) (pv m) (pv B)) 0 := by
  inv_proof

theorem ty_inv_app : [] ⊢ₕ (∀ₕ G a a₁ a₂ B,
    fIsF a (pp (pn 1) (pp (pv a₁) (pv a₂))) →ₕ TyH (pv G) (pv a) (pv B) →ₕ
    ∃ₕ A, TyH (pv G) (pv a₁) (arrP (pv A) (pv B)) ∧ₕ TyH (pv G) (pv a₂) (pv A)) 0 := by
  inv_proof

theorem ty_inv_lam : [] ⊢ₕ (∀ₕ G a A₀ b B,
    fIsF a (pp (pn 2) (pp (pv A₀) (pv b))) →ₕ TyH (pv G) (pv a) (pv B) →ₕ
    ∃ₕ B',
      fAnds [fIsF B (arrP (pv A₀) (pv B')), TyH (ps (pp (pv A₀) (pv G))) (pv b) (pv B'), OkH (pv A₀)]) 0 := by
  inv_proof

theorem ty_inv_zero : [] ⊢ₕ (∀ₕ G a r B,
    fIsF a (pp (pn 3) (pv r)) →ₕ TyH (pv G) (pv a) (pv B) →ₕ r =ₕ tZ ∧ₕ B =ₕ tZ) 0 := by
  inv_proof

theorem ty_inv_succ : [] ⊢ₕ (∀ₕ G a a' B,
    fIsF a (pp (pn 4) (pv a')) →ₕ TyH (pv G) (pv a) (pv B) →ₕ B =ₕ tZ ∧ₕ TyH (pv G) (pv a') (pn 0)) 0 := by
  inv_proof

theorem ty_inv_rect : [] ⊢ₕ (∀ₕ G a z f n B,
    fIsF a (rectP (pv z) (pv f) (pv n)) →ₕ TyH (pv G) (pv a) (pv B) →ₕ
    fAnds [TyH (pv G) (pv z) (pv B), TyH (pv G) (pv f) (arrP (pn 0) (arrP (pv B) (pv B))),
      TyH (pv G) (pv n) (pn 0)]) 0 := by
  inv_proof

theorem ty_inv_pair : [] ⊢ₕ (∀ₕ G a a₁ a₂ B,
    fIsF a (pp (pn 6) (pp (pv a₁) (pv a₂))) →ₕ TyH (pv G) (pv a) (pv B) →ₕ
    ∃ₕ A₁ A₂,
      fAnds [fIsF B (prodP (pv A₁) (pv A₂)), TyH (pv G) (pv a₁) (pv A₁), TyH (pv G) (pv a₂) (pv A₂)]) 0 := by
  inv_proof

theorem ty_inv_fst : [] ⊢ₕ (∀ₕ G a a' B,
    fIsF a (pp (pn 7) (pv a')) →ₕ TyH (pv G) (pv a) (pv B) →ₕ
    ∃ₕ B₂, TyH (pv G) (pv a') (prodP (pv B) (pv B₂))) 0 := by
  inv_proof

theorem ty_inv_snd : [] ⊢ₕ (∀ₕ G a a' B,
    fIsF a (pp (pn 8) (pv a')) →ₕ TyH (pv G) (pv a) (pv B) →ₕ
    ∃ₕ B₁, TyH (pv G) (pv a') (prodP (pv B₁) (pv B))) 0 := by
  inv_proof

theorem ty_inv_big : [] ⊢ₕ (∀ₕ G a h r B,
    fIsF a (pp (ps9 (pv h)) (pv r)) →ₕ fNot (TyH (pv G) (pv a) (pv B))) 0 := by
  simp only [ps9]; inv_proof

theorem ok_inv_0 : [] ⊢ₕ (∀ₕ A r, fIsF A (pp (pn 0) (pv r)) →ₕ OkH (pv A) →ₕ A =ₕ tZ) 0 := by
  inv_proof

theorem ok_inv_1 : [] ⊢ₕ (∀ₕ A X Y,
    fIsF A (arrP (pv X) (pv Y)) →ₕ OkH (pv A) →ₕ OkH (pv X) ∧ₕ OkH (pv Y)) 0 := by
  inv_proof

theorem ok_inv_2 : [] ⊢ₕ (∀ₕ A X Y,
    fIsF A (prodP (pv X) (pv Y)) →ₕ OkH (pv A) →ₕ OkH (pv X) ∧ₕ OkH (pv Y)) 0 := by
  inv_proof

theorem ok_inv_big : [] ⊢ₕ (∀ₕ A h r,
    fIsF A (pp (ps (ps (ps (pv h)))) (pv r)) →ₕ fNot (OkH (pv A))) 0 := by
  inv_proof

end TyInv

section TyIntro
open PT

theorem ty_intro_var : [] ⊢ₕ (∀ₕ G a m B,
    fIsF a (pp (pn 0) (pv m)) →ₕ LkH (pv G) (pv m) (pv B) →ₕ TyH (pv G) (pv a) (pv B)) 0 := by
  intro_proof

theorem ty_intro_app : [] ⊢ₕ (∀ₕ G a a₁ a₂ A B,
    fIsF a (pp (pn 1) (pp (pv a₁) (pv a₂))) →ₕ TyH (pv G) (pv a₁) (arrP (pv A) (pv B)) →ₕ
    TyH (pv G) (pv a₂) (pv A) →ₕ TyH (pv G) (pv a) (pv B)) 0 := by
  intro_proof

theorem ty_intro_lam : [] ⊢ₕ (∀ₕ G a A₀ b B,
    fIsF a (pp (pn 2) (pp (pv A₀) (pv b))) →ₕ TyH (ps (pp (pv A₀) (pv G))) (pv b) (pv B) →ₕ
    OkH (pv A₀) →ₕ TyH (pv G) (pv a) (arrP (pv A₀) (pv B))) 0 := by
  intro_proof

theorem ty_intro_zero : [] ⊢ₕ (∀ₕ G a,
    fIsF a (pp (pn 3) (pn 0)) →ₕ TyH (pv G) (pv a) (pn 0)) 0 := by
  intro_proof

theorem ty_intro_succ : [] ⊢ₕ (∀ₕ G a a',
    fIsF a (pp (pn 4) (pv a')) →ₕ TyH (pv G) (pv a') (pn 0) →ₕ TyH (pv G) (pv a) (pn 0)) 0 := by
  intro_proof

theorem ty_intro_rect : [] ⊢ₕ (∀ₕ G a z f n A,
    fIsF a (rectP (pv z) (pv f) (pv n)) →ₕ TyH (pv G) (pv z) (pv A) →ₕ
    TyH (pv G) (pv f) (arrP (pn 0) (arrP (pv A) (pv A))) →ₕ TyH (pv G) (pv n) (pn 0) →ₕ
    TyH (pv G) (pv a) (pv A)) 0 := by
  intro_proof

theorem ty_intro_pair : [] ⊢ₕ (∀ₕ G a a₁ a₂ A₁ A₂,
    fIsF a (pp (pn 6) (pp (pv a₁) (pv a₂))) →ₕ TyH (pv G) (pv a₁) (pv A₁) →ₕ
    TyH (pv G) (pv a₂) (pv A₂) →ₕ TyH (pv G) (pv a) (prodP (pv A₁) (pv A₂))) 0 := by
  intro_proof

theorem ty_intro_fst : [] ⊢ₕ (∀ₕ G a a' A B,
    fIsF a (pp (pn 7) (pv a')) →ₕ TyH (pv G) (pv a') (prodP (pv A) (pv B)) →ₕ
    TyH (pv G) (pv a) (pv A)) 0 := by
  intro_proof

theorem ty_intro_snd : [] ⊢ₕ (∀ₕ G a a' A B,
    fIsF a (pp (pn 8) (pv a')) →ₕ TyH (pv G) (pv a') (prodP (pv A) (pv B)) →ₕ
    TyH (pv G) (pv a) (pv B)) 0 := by
  intro_proof

theorem ok_intro_0 : [] ⊢ₕ OkH (pn 0) 0 := by
  intro_proof

theorem ok_intro_1 : [] ⊢ₕ (∀ₕ A X Y,
    fIsF A (arrP (pv X) (pv Y)) →ₕ OkH (pv X) →ₕ OkH (pv Y) →ₕ OkH (pv A)) 0 := by
  intro_proof

theorem ok_intro_2 : [] ⊢ₕ (∀ₕ A X Y,
    fIsF A (prodP (pv X) (pv Y)) →ₕ OkH (pv X) →ₕ OkH (pv Y) →ₕ OkH (pv A)) 0 := by
  intro_proof

end TyIntro

end Rz
