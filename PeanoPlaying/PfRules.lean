import PeanoPlaying.PfSyntax
import PeanoPlaying.Faithful
import PeanoPlaying.HATable

/-!
# Coded HA proofs: the provability predicate

The coded proof rules of `LPf`, together with the auxiliary relations they
use (opening a binder, closed terms), as one rule formula `JustPf` for
derivation tables. Facts are tagged:

* `otF d t s r`: the term `r` is `t` with index `d` opened by `s`;
* `ofF d φ s ψ`: the same for formulas;
* `ctF t`: `t` is a closed term;
* `pfF Γ φ`: `Γ ⊢ φ`;
* `ocF φ t ψ`, `ioF φ a φ₀ φa φs`, `eoF φ t u φt φu`: bundles of opening facts
  used by `∀E`/`∃I`, induction and `=`-substitution, so that no rule has more
  than three premises.

`Pr(x) := Der_JustPf(pfF 0 x)` is HA provability, and `pr_complete` says
that it holds of the code of every HA theorem.
-/

namespace PC

open Rz Rz.DSL

/-! ## Codes and facts -/

def bvC (k : Nat) : Nat := sp 0 k
def pvC (a : Nat) : Nat := sp 1 a
def zC : Nat := sp 2 0
def sC (t : Nat) : Nat := sp 3 t
def aC (t u : Nat) : Nat := sp 4 (sp t u)
def mC (t u : Nat) : Nat := sp 5 (sp t u)
def eqC (t u : Nat) : Nat := sp 0 (sp t u)
def botC : Nat := sp 1 0
def andC (φ ψ : Nat) : Nat := sp 2 (sp φ ψ)
def orC (φ ψ : Nat) : Nat := sp 3 (sp φ ψ)
def impC (φ ψ : Nat) : Nat := sp 4 (sp φ ψ)
def exC (φ : Nat) : Nat := sp 5 φ
def allC (φ : Nat) : Nat := sp 6 φ
def cnsC (φ G : Nat) : Nat := sp φ G + 1

def otF (d t s r : Nat) : Nat := sp 0 (sp d (sp t (sp s r)))
def ofF (d φ s ψ : Nat) : Nat := sp 1 (sp d (sp φ (sp s ψ)))
def ctF (t : Nat) : Nat := sp 2 t
def pfF (G φ : Nat) : Nat := sp 3 (sp G φ)
def ocF (φ t ψ : Nat) : Nat := sp 4 (sp φ (sp t ψ))
def ioF (φ a φ₀ φa φs : Nat) : Nat := sp 5 (sp φ (sp a (sp φ₀ (sp φa φs))))
def eoF (φ t u φt φu : Nat) : Nat := sp 6 (sp φ (sp t (sp u (sp φt φu))))

/-! Code and fact patterns, as trees of pairs (`Encode.lean`). -/
namespace D
open PT
@[simp] def bvP (k : PT) : PT := pp (pn 0) k
@[simp] def pvP (a : PT) : PT := pp (pn 1) a
@[simp] def zP : PT := pp (pn 2) (pn 0)
@[simp] def sP (t : PT) : PT := pp (pn 3) t
@[simp] def aP (t u : PT) : PT := pp (pn 4) (pp t u)
@[simp] def mP (t u : PT) : PT := pp (pn 5) (pp t u)
@[simp] def eqP (t u : PT) : PT := pp (pn 0) (pp t u)
@[simp] def botP : PT := pp (pn 1) (pn 0)
@[simp] def andP (φ ψ : PT) : PT := pp (pn 2) (pp φ ψ)
@[simp] def orP (φ ψ : PT) : PT := pp (pn 3) (pp φ ψ)
@[simp] def impP (φ ψ : PT) : PT := pp (pn 4) (pp φ ψ)
@[simp] def exP (φ : PT) : PT := pp (pn 5) φ
@[simp] def allP (φ : PT) : PT := pp (pn 6) φ
@[simp] def cnsP (φ G : PT) : PT := ps (pp φ G)
@[simp] def otP (d t s r : PT) : PT := pp (pn 0) (pp d (pp t (pp s r)))
@[simp] def ofP (d φ s ψ : PT) : PT := pp (pn 1) (pp d (pp φ (pp s ψ)))
@[simp] def ctP (t : PT) : PT := pp (pn 2) t
@[simp] def pfP (G φ : PT) : PT := pp (pn 3) (pp G φ)
@[simp] def ocP (φ t ψ : PT) : PT := pp (pn 4) (pp φ (pp t ψ))
@[simp] def ioP (φ a φ₀ φa φs : PT) : PT := pp (pn 5) (pp φ (pp a (pp φ₀ (pp φa φs))))
@[simp] def eoP (φ t u φt φu : PT) : PT := pp (pn 6) (pp φ (pp t (pp u (pp φt φu))))
end D

open D

/-! ## Truth of the HA relations used by tables -/

theorem eval_lift (e : Nat → Nat) (n : Nat) (a : HA.Tm) : eval (scons n e) (HA.Tm.lift a) = eval e a := by
  rw [HA.Tm.lift, eval_subst]; rfl

theorem sat_lt (e : Nat → Nat) (a b : HA.Tm) : sat e (HA.Formula.lt a b) ↔ eval e a < eval e b := by
  simp only [HA.Formula.lt, sat_ex, sat_eq, eval, eval_lift, scons_zero]
  exact exists_add_succ _ _

theorem sat_mod (e : Nat → Nat) (s m x : HA.Tm) :
    sat e (HA.Formula.mod s m x) ↔ ∃ q, eval e s = q * eval e m + eval e x ∧ eval e x < eval e m := by
  simp only [HA.Formula.mod, sat_ex, sat_and, sat_eq, eval, eval_lift, scons_zero]
  constructor
  · rintro ⟨q, h₁, h₂⟩
    refine ⟨q, h₁, ?_⟩
    have := (sat_lt (scons q e) _ _).mp h₂
    rwa [eval_lift, eval_lift] at this
  · rintro ⟨q, h₁, h₂⟩
    refine ⟨q, h₁, ?_⟩
    rw [sat_lt, eval_lift, eval_lift]; exact h₂

theorem sat_beta (e : Nat → Nat) (s t i x : HA.Tm) :
    sat e (HA.Formula.beta s t i x) ↔ beta (eval e s) (eval e t) (eval e i) = eval e x := by
  rw [HA.Formula.beta, sat_mod, beta]
  exact mod_iff _ _ _ (Nat.succ_pos _)

theorem sat_fe (e : Nat → Nat) (s t i y : HA.Tm) :
    sat e (HA.Formula.fe s t i y) ↔ ∃ j < eval e i, beta (eval e s) (eval e t) j = eval e y := by
  simp only [HA.Formula.fe, sat_ex, sat_and, sat_lt, sat_beta, eval, eval_lift, scons_zero]

/-- The meaning of `der`, for a rule formula with a known meaning. -/
theorem sat_der (J : HA.Formula) (R : (Nat → Prop) → Nat → Prop)
    (hJ : ∀ e, sat e J ↔ R (Below (e 3) (e 2) (e 1)) (e 0)) (e : Nat → Nat) (f : HA.Tm) :
    sat e (HA.Formula.der J f) ↔ DerSem R (eval e f) := by
  have hr : ∀ (e : Nat → Nat) (s t i x : HA.Tm), sat e (HA.Formula.rule J s t i x) ↔
      R (Below (eval e s) (eval e t) (eval e i)) (eval e x) := by
    intro e s t i x
    rw [HA.Formula.rule, sat_subst, hJ]; rfl
  simp only [HA.Formula.der, HA.Formula.tab, sat_ex, sat_and, sat_all, sat_imp, sat_fe, sat_lt,
    sat_beta, hr, eval, eval_lift, scons_zero, scons_succ, DerSem]
  constructor
  · rintro ⟨s, t, n, ⟨j, hj, hb⟩, hall⟩
    refine ⟨s, t, n, ⟨j, hj, hb⟩, fun i hi => ?_⟩
    obtain ⟨x, hx, hR⟩ := hall i hi
    rw [hx]; exact hR
  · rintro ⟨s, t, n, ⟨j, hj, hb⟩, hall⟩
    exact ⟨s, t, n, ⟨j, hj, hb⟩, fun i hi => ⟨_, rfl, hall i hi⟩⟩

section Rules
variable (s t i x : T)

open D PT in
def pfRules : List F := [
  -- otBvLt
  fEx fun d => fEx fun k => fEx fun u => fAnds [fIs x (otP (pv d) (bvP (pv k)) (pv u) (bvP (pv k))), fLt k d],
  -- otBvGt
  fEx fun d => fEx fun k => fEx fun u => fAnds [fIs x (otP (pv d) (bvP (pv k)) (pv u) (bvP (pv k))), fLt d k],
  -- otBvEq
  fEx fun d => fEx fun u => fIs x (otP (pv d) (bvP (pv d)) (pv u) (pv u)),
  -- otPv
  fEx fun d => fEx fun a => fEx fun u => fIs x (otP (pv d) (pvP (pv a)) (pv u) (pvP (pv a))),
  -- otZ
  fEx fun d => fEx fun u => fIs x (otP (pv d) zP (pv u) zP),
  -- otS
  fEx fun d => fEx fun w => fEx fun u => fEx fun r => fAnds [fIs x (otP (pv d) (sP (pv w)) (pv u) (sP (pv r))), fPrem s t i (otP (pv d) (pv w) (pv u) (pv r))],
  -- otA
  fEx fun d => fEx fun w₁ => fEx fun w₂ => fEx fun u => fEx fun r₁ => fEx fun r₂ => fAnds [fIs x (otP (pv d) (aP (pv w₁) (pv w₂)) (pv u) (aP (pv r₁) (pv r₂))), fPrem s t i (otP (pv d) (pv w₁) (pv u) (pv r₁)), fPrem s t i (otP (pv d) (pv w₂) (pv u) (pv r₂))],
  -- otM
  fEx fun d => fEx fun w₁ => fEx fun w₂ => fEx fun u => fEx fun r₁ => fEx fun r₂ => fAnds [fIs x (otP (pv d) (mP (pv w₁) (pv w₂)) (pv u) (mP (pv r₁) (pv r₂))), fPrem s t i (otP (pv d) (pv w₁) (pv u) (pv r₁)), fPrem s t i (otP (pv d) (pv w₂) (pv u) (pv r₂))],
  -- ofEq
  fEx fun d => fEx fun w₁ => fEx fun w₂ => fEx fun u => fEx fun r₁ => fEx fun r₂ => fAnds [fIs x (ofP (pv d) (eqP (pv w₁) (pv w₂)) (pv u) (eqP (pv r₁) (pv r₂))), fPrem s t i (otP (pv d) (pv w₁) (pv u) (pv r₁)), fPrem s t i (otP (pv d) (pv w₂) (pv u) (pv r₂))],
  -- ofBot
  fEx fun d => fEx fun u => fIs x (ofP (pv d) botP (pv u) botP),
  -- ofAnd
  fEx fun d => fEx fun φ => fEx fun ψ => fEx fun u => fEx fun φ' => fEx fun ψ' => fAnds [fIs x (ofP (pv d) (andP (pv φ) (pv ψ)) (pv u) (andP (pv φ') (pv ψ'))), fPrem s t i (ofP (pv d) (pv φ) (pv u) (pv φ')), fPrem s t i (ofP (pv d) (pv ψ) (pv u) (pv ψ'))],
  -- ofOr
  fEx fun d => fEx fun φ => fEx fun ψ => fEx fun u => fEx fun φ' => fEx fun ψ' => fAnds [fIs x (ofP (pv d) (orP (pv φ) (pv ψ)) (pv u) (orP (pv φ') (pv ψ'))), fPrem s t i (ofP (pv d) (pv φ) (pv u) (pv φ')), fPrem s t i (ofP (pv d) (pv ψ) (pv u) (pv ψ'))],
  -- ofImp
  fEx fun d => fEx fun φ => fEx fun ψ => fEx fun u => fEx fun φ' => fEx fun ψ' => fAnds [fIs x (ofP (pv d) (impP (pv φ) (pv ψ)) (pv u) (impP (pv φ') (pv ψ'))), fPrem s t i (ofP (pv d) (pv φ) (pv u) (pv φ')), fPrem s t i (ofP (pv d) (pv ψ) (pv u) (pv ψ'))],
  -- ofEx
  fEx fun d => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIs x (ofP (pv d) (exP (pv φ)) (pv u) (exP (pv φ'))), fPrem s t i (ofP (ps (pv d)) (pv φ) (pv u) (pv φ'))],
  -- ofAll
  fEx fun d => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIs x (ofP (pv d) (allP (pv φ)) (pv u) (allP (pv φ'))), fPrem s t i (ofP (ps (pv d)) (pv φ) (pv u) (pv φ'))],
  -- ctPv
  fEx fun a => fIs x (ctP (pvP (pv a))),
  -- ctZ
  fIs x (ctP zP),
  -- ctS
  fEx fun w => fAnds [fIs x (ctP (sP (pv w))), fPrem s t i (ctP (pv w))],
  -- ctA
  fEx fun w => fEx fun u => fAnds [fIs x (ctP (aP (pv w) (pv u))), fPrem s t i (ctP (pv w)), fPrem s t i (ctP (pv u))],
  -- ctM
  fEx fun w => fEx fun u => fAnds [fIs x (ctP (mP (pv w) (pv u))), fPrem s t i (ctP (pv w)), fPrem s t i (ctP (pv u))],
  -- hyp
  fEx fun φ => fEx fun G => fIs x (pfP (cnsP (pv φ) (pv G)) (pv φ)),
  -- weak
  fEx fun φ => fEx fun ψ => fEx fun G => fAnds [fIs x (pfP (cnsP (pv ψ) (pv G)) (pv φ)), fPrem s t i (pfP (pv G) (pv φ))],
  -- andI
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (andP (pv φ) (pv ψ))), fPrem s t i (pfP (pv G) (pv φ)), fPrem s t i (pfP (pv G) (pv ψ))],
  -- andE₁
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (pv φ)), fPrem s t i (pfP (pv G) (andP (pv φ) (pv ψ)))],
  -- andE₂
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (pv ψ)), fPrem s t i (pfP (pv G) (andP (pv φ) (pv ψ)))],
  -- orI₁
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (orP (pv φ) (pv ψ))), fPrem s t i (pfP (pv G) (pv φ))],
  -- orI₂
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (orP (pv φ) (pv ψ))), fPrem s t i (pfP (pv G) (pv ψ))],
  -- orE
  fEx fun G => fEx fun φ => fEx fun ψ => fEx fun χ => fAnds [fIs x (pfP (pv G) (pv χ)), fPrem s t i (pfP (pv G) (orP (pv φ) (pv ψ))), fPrem s t i (pfP (cnsP (pv φ) (pv G)) (pv χ)), fPrem s t i (pfP (cnsP (pv ψ) (pv G)) (pv χ))],
  -- impI
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (impP (pv φ) (pv ψ))), fPrem s t i (pfP (cnsP (pv φ) (pv G)) (pv ψ))],
  -- impE
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIs x (pfP (pv G) (pv ψ)), fPrem s t i (pfP (pv G) (impP (pv φ) (pv ψ))), fPrem s t i (pfP (pv G) (pv φ))],
  -- botE
  fEx fun G => fEx fun φ => fAnds [fIs x (pfP (pv G) (pv φ)), fPrem s t i (pfP (pv G) botP)],
  -- allI
  fEx fun G => fEx fun φ => fEx fun a => fEx fun φ' => fAnds [fIs x (pfP (pv G) (allP (pv φ))), fPrem s t i (ofP (pn 0) (pv φ) (pvP (pv a)) (pv φ')), fPrem s t i (pfP (pv G) (pv φ')), fLt G a, fLt φ a],
  -- ocI
  fEx fun φ => fEx fun w => fEx fun φ' => fAnds [fIs x (ocP (pv φ) (pv w) (pv φ')), fPrem s t i (ofP (pn 0) (pv φ) (pv w) (pv φ')), fPrem s t i (ctP (pv w))],
  -- ioI
  fEx fun φ => fEx fun a => fEx fun φ₀ => fEx fun φa => fEx fun φs => fAnds [fIs x (ioP (pv φ) (pv a) (pv φ₀) (pv φa) (pv φs)), fPrem s t i (ofP (pn 0) (pv φ) zP (pv φ₀)), fPrem s t i (ofP (pn 0) (pv φ) (pvP (pv a)) (pv φa)), fPrem s t i (ofP (pn 0) (pv φ) (sP (pvP (pv a))) (pv φs))],
  -- eoI
  fEx fun φ => fEx fun w => fEx fun u => fEx fun φt => fEx fun φu => fAnds [fIs x (eoP (pv φ) (pv w) (pv u) (pv φt) (pv φu)), fPrem s t i (ocP (pv φ) (pv w) (pv φt)), fPrem s t i (ocP (pv φ) (pv u) (pv φu))],
  -- allE
  fEx fun G => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIs x (pfP (pv G) (pv φ')), fPrem s t i (pfP (pv G) (allP (pv φ))), fPrem s t i (ocP (pv φ) (pv u) (pv φ'))],
  -- exI
  fEx fun G => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIs x (pfP (pv G) (exP (pv φ))), fPrem s t i (pfP (pv G) (pv φ')), fPrem s t i (ocP (pv φ) (pv u) (pv φ'))],
  -- exE
  fEx fun G => fEx fun φ => fEx fun ψ => fEx fun a => fEx fun φ' => fAnds [fIs x (pfP (pv G) (pv ψ)), fPrem s t i (pfP (pv G) (exP (pv φ))), fPrem s t i (ofP (pn 0) (pv φ) (pvP (pv a)) (pv φ')), fPrem s t i (pfP (cnsP (pv φ') (pv G)) (pv ψ)), fLt G a, fLt φ a, fLt ψ a],
  -- refl
  fEx fun G => fEx fun w => fIs x (pfP (pv G) (eqP (pv w) (pv w))),
  -- eqSubst
  fEx fun G => fEx fun φ => fEx fun w => fEx fun u => fEx fun φt => fEx fun φu => fAnds [fIs x (pfP (pv G) (pv φu)), fPrem s t i (pfP (pv G) (eqP (pv w) (pv u))), fPrem s t i (eoP (pv φ) (pv w) (pv u) (pv φt) (pv φu)), fPrem s t i (pfP (pv G) (pv φt))],
  -- zeroNeSucc
  fEx fun G => fEx fun w => fAnds [fIs x (pfP (pv G) botP), fPrem s t i (pfP (pv G) (eqP zP (sP (pv w))))],
  -- succInj
  fEx fun G => fEx fun w => fEx fun u => fAnds [fIs x (pfP (pv G) (eqP (pv w) (pv u))), fPrem s t i (pfP (pv G) (eqP (sP (pv w)) (sP (pv u))))],
  -- addZero
  fEx fun G => fEx fun w => fIs x (pfP (pv G) (eqP (aP (pv w) zP) (pv w))),
  -- addSucc
  fEx fun G => fEx fun w => fEx fun u => fIs x (pfP (pv G) (eqP (aP (pv w) (sP (pv u))) (sP (aP (pv w) (pv u))))),
  -- mulZero
  fEx fun G => fEx fun w => fIs x (pfP (pv G) (eqP (mP (pv w) zP) zP)),
  -- mulSucc
  fEx fun G => fEx fun w => fEx fun u => fIs x (pfP (pv G) (eqP (mP (pv w) (sP (pv u))) (aP (mP (pv w) (pv u)) (pv w)))),
  -- ind
  fEx fun G => fEx fun φ => fEx fun a => fEx fun φ₀ => fEx fun φa => fEx fun φs => fAnds [fIs x (pfP (pv G) (allP (pv φ))), fPrem s t i (ioP (pv φ) (pv a) (pv φ₀) (pv φa) (pv φs)), fPrem s t i (pfP (pv G) (pv φ₀)), fPrem s t i (pfP (pv G) (impP (pv φa) (pv φs))), fLt G a, fLt φ a]]

end Rules

def RPf (E : Nat → Prop) (x : Nat) : Prop :=
  (∃ d k u, x = otF d (bvC k) u (bvC k) ∧ k < d) ∨
  (∃ d k u, x = otF d (bvC k) u (bvC k) ∧ d < k) ∨
  (∃ d u, x = otF d (bvC d) u u) ∨
  (∃ d a u, x = otF d (pvC a) u (pvC a)) ∨
  (∃ d u, x = otF d zC u zC) ∨
  (∃ d w u r, x = otF d (sC w) u (sC r) ∧ E (otF d w u r)) ∨
  (∃ d w₁ w₂ u r₁ r₂, x = otF d (aC w₁ w₂) u (aC r₁ r₂) ∧ E (otF d w₁ u r₁) ∧ E (otF d w₂ u r₂)) ∨
  (∃ d w₁ w₂ u r₁ r₂, x = otF d (mC w₁ w₂) u (mC r₁ r₂) ∧ E (otF d w₁ u r₁) ∧ E (otF d w₂ u r₂)) ∨
  (∃ d w₁ w₂ u r₁ r₂, x = ofF d (eqC w₁ w₂) u (eqC r₁ r₂) ∧ E (otF d w₁ u r₁) ∧ E (otF d w₂ u r₂)) ∨
  (∃ d u, x = ofF d botC u botC) ∨
  (∃ d φ ψ u φ' ψ', x = ofF d (andC φ ψ) u (andC φ' ψ') ∧ E (ofF d φ u φ') ∧ E (ofF d ψ u ψ')) ∨
  (∃ d φ ψ u φ' ψ', x = ofF d (orC φ ψ) u (orC φ' ψ') ∧ E (ofF d φ u φ') ∧ E (ofF d ψ u ψ')) ∨
  (∃ d φ ψ u φ' ψ', x = ofF d (impC φ ψ) u (impC φ' ψ') ∧ E (ofF d φ u φ') ∧ E (ofF d ψ u ψ')) ∨
  (∃ d φ u φ', x = ofF d (exC φ) u (exC φ') ∧ E (ofF (d + 1) φ u φ')) ∨
  (∃ d φ u φ', x = ofF d (allC φ) u (allC φ') ∧ E (ofF (d + 1) φ u φ')) ∨
  (∃ a, x = ctF (pvC a)) ∨
  (x = ctF zC) ∨
  (∃ w, x = ctF (sC w) ∧ E (ctF w)) ∨
  (∃ w u, x = ctF (aC w u) ∧ E (ctF w) ∧ E (ctF u)) ∨
  (∃ w u, x = ctF (mC w u) ∧ E (ctF w) ∧ E (ctF u)) ∨
  (∃ φ G, x = pfF (cnsC φ G) φ) ∨
  (∃ φ ψ G, x = pfF (cnsC ψ G) φ ∧ E (pfF G φ)) ∨
  (∃ G φ ψ, x = pfF G (andC φ ψ) ∧ E (pfF G φ) ∧ E (pfF G ψ)) ∨
  (∃ G φ ψ, x = pfF G φ ∧ E (pfF G (andC φ ψ))) ∨
  (∃ G φ ψ, x = pfF G ψ ∧ E (pfF G (andC φ ψ))) ∨
  (∃ G φ ψ, x = pfF G (orC φ ψ) ∧ E (pfF G φ)) ∨
  (∃ G φ ψ, x = pfF G (orC φ ψ) ∧ E (pfF G ψ)) ∨
  (∃ G φ ψ χ, x = pfF G χ ∧ E (pfF G (orC φ ψ)) ∧ E (pfF (cnsC φ G) χ) ∧ E (pfF (cnsC ψ G) χ)) ∨
  (∃ G φ ψ, x = pfF G (impC φ ψ) ∧ E (pfF (cnsC φ G) ψ)) ∨
  (∃ G φ ψ, x = pfF G ψ ∧ E (pfF G (impC φ ψ)) ∧ E (pfF G φ)) ∨
  (∃ G φ, x = pfF G φ ∧ E (pfF G botC)) ∨
  (∃ G φ a φ', x = pfF G (allC φ) ∧ E (ofF 0 φ (pvC a) φ') ∧ E (pfF G φ') ∧ G < a ∧ φ < a) ∨
  (∃ φ w φ', x = ocF φ w φ' ∧ E (ofF 0 φ w φ') ∧ E (ctF w)) ∨
  (∃ φ a φ₀ φa φs, x = ioF φ a φ₀ φa φs ∧ E (ofF 0 φ zC φ₀) ∧ E (ofF 0 φ (pvC a) φa) ∧ E (ofF 0 φ (sC (pvC a)) φs)) ∨
  (∃ φ w u φt φu, x = eoF φ w u φt φu ∧ E (ocF φ w φt) ∧ E (ocF φ u φu)) ∨
  (∃ G φ u φ', x = pfF G φ' ∧ E (pfF G (allC φ)) ∧ E (ocF φ u φ')) ∨
  (∃ G φ u φ', x = pfF G (exC φ) ∧ E (pfF G φ') ∧ E (ocF φ u φ')) ∨
  (∃ G φ ψ a φ', x = pfF G ψ ∧ E (pfF G (exC φ)) ∧ E (ofF 0 φ (pvC a) φ') ∧ E (pfF (cnsC φ' G) ψ) ∧ G < a ∧ φ < a ∧ ψ < a) ∨
  (∃ G w, x = pfF G (eqC w w)) ∨
  (∃ G φ w u φt φu, x = pfF G φu ∧ E (pfF G (eqC w u)) ∧ E (eoF φ w u φt φu) ∧ E (pfF G φt)) ∨
  (∃ G w, x = pfF G botC ∧ E (pfF G (eqC zC (sC w)))) ∨
  (∃ G w u, x = pfF G (eqC w u) ∧ E (pfF G (eqC (sC w) (sC u)))) ∨
  (∃ G w, x = pfF G (eqC (aC w zC) w)) ∨
  (∃ G w u, x = pfF G (eqC (aC w (sC u)) (sC (aC w u)))) ∨
  (∃ G w, x = pfF G (eqC (mC w zC) zC)) ∨
  (∃ G w u, x = pfF G (eqC (mC w (sC u)) (aC (mC w u) w))) ∨
  (∃ G φ a φ₀ φa φs, x = pfF G (allC φ) ∧ E (ioF φ a φ₀ φa φs) ∧ E (pfF G φ₀) ∧ E (pfF G (impC φa φs)) ∧ G < a ∧ φ < a)

section Intro
variable {E : Nat → Prop}

theorem RPf.otBvLt {d : Nat} {k : Nat} {u : Nat} (s0 : k < d) :
    RPf E (otF d (bvC k) u (bvC k)) := by
  unfold RPf; left; exact ⟨d, k, u, rfl, s0⟩

theorem RPf.otBvGt {d : Nat} {k : Nat} {u : Nat} (s0 : d < k) :
    RPf E (otF d (bvC k) u (bvC k)) := by
  unfold RPf; iterate 1 right
  left; exact ⟨d, k, u, rfl, s0⟩

theorem RPf.otBvEq {d : Nat} {u : Nat}  :
    RPf E (otF d (bvC d) u u) := by
  unfold RPf; iterate 2 right
  left; exact ⟨d, u, rfl⟩

theorem RPf.otPv {d : Nat} {a : Nat} {u : Nat}  :
    RPf E (otF d (pvC a) u (pvC a)) := by
  unfold RPf; iterate 3 right
  left; exact ⟨d, a, u, rfl⟩

theorem RPf.otZ {d : Nat} {u : Nat}  :
    RPf E (otF d zC u zC) := by
  unfold RPf; iterate 4 right
  left; exact ⟨d, u, rfl⟩

theorem RPf.otS {d : Nat} {w : Nat} {u : Nat} {r : Nat} (h0 : E (otF d w u r)) :
    RPf E (otF d (sC w) u (sC r)) := by
  unfold RPf; iterate 5 right
  left; exact ⟨d, w, u, r, rfl, h0⟩

theorem RPf.otA {d : Nat} {w₁ : Nat} {w₂ : Nat} {u : Nat} {r₁ : Nat} {r₂ : Nat} (h0 : E (otF d w₁ u r₁)) (h1 : E (otF d w₂ u r₂)) :
    RPf E (otF d (aC w₁ w₂) u (aC r₁ r₂)) := by
  unfold RPf; iterate 6 right
  left; exact ⟨d, w₁, w₂, u, r₁, r₂, rfl, h0, h1⟩

theorem RPf.otM {d : Nat} {w₁ : Nat} {w₂ : Nat} {u : Nat} {r₁ : Nat} {r₂ : Nat} (h0 : E (otF d w₁ u r₁)) (h1 : E (otF d w₂ u r₂)) :
    RPf E (otF d (mC w₁ w₂) u (mC r₁ r₂)) := by
  unfold RPf; iterate 7 right
  left; exact ⟨d, w₁, w₂, u, r₁, r₂, rfl, h0, h1⟩

theorem RPf.ofEq {d : Nat} {w₁ : Nat} {w₂ : Nat} {u : Nat} {r₁ : Nat} {r₂ : Nat} (h0 : E (otF d w₁ u r₁)) (h1 : E (otF d w₂ u r₂)) :
    RPf E (ofF d (eqC w₁ w₂) u (eqC r₁ r₂)) := by
  unfold RPf; iterate 8 right
  left; exact ⟨d, w₁, w₂, u, r₁, r₂, rfl, h0, h1⟩

theorem RPf.ofBot {d : Nat} {u : Nat}  :
    RPf E (ofF d botC u botC) := by
  unfold RPf; iterate 9 right
  left; exact ⟨d, u, rfl⟩

theorem RPf.ofAnd {d : Nat} {φ : Nat} {ψ : Nat} {u : Nat} {φ' : Nat} {ψ' : Nat} (h0 : E (ofF d φ u φ')) (h1 : E (ofF d ψ u ψ')) :
    RPf E (ofF d (andC φ ψ) u (andC φ' ψ')) := by
  unfold RPf; iterate 10 right
  left; exact ⟨d, φ, ψ, u, φ', ψ', rfl, h0, h1⟩

theorem RPf.ofOr {d : Nat} {φ : Nat} {ψ : Nat} {u : Nat} {φ' : Nat} {ψ' : Nat} (h0 : E (ofF d φ u φ')) (h1 : E (ofF d ψ u ψ')) :
    RPf E (ofF d (orC φ ψ) u (orC φ' ψ')) := by
  unfold RPf; iterate 11 right
  left; exact ⟨d, φ, ψ, u, φ', ψ', rfl, h0, h1⟩

theorem RPf.ofImp {d : Nat} {φ : Nat} {ψ : Nat} {u : Nat} {φ' : Nat} {ψ' : Nat} (h0 : E (ofF d φ u φ')) (h1 : E (ofF d ψ u ψ')) :
    RPf E (ofF d (impC φ ψ) u (impC φ' ψ')) := by
  unfold RPf; iterate 12 right
  left; exact ⟨d, φ, ψ, u, φ', ψ', rfl, h0, h1⟩

theorem RPf.ofEx {d : Nat} {φ : Nat} {u : Nat} {φ' : Nat} (h0 : E (ofF (d + 1) φ u φ')) :
    RPf E (ofF d (exC φ) u (exC φ')) := by
  unfold RPf; iterate 13 right
  left; exact ⟨d, φ, u, φ', rfl, h0⟩

theorem RPf.ofAll {d : Nat} {φ : Nat} {u : Nat} {φ' : Nat} (h0 : E (ofF (d + 1) φ u φ')) :
    RPf E (ofF d (allC φ) u (allC φ')) := by
  unfold RPf; iterate 14 right
  left; exact ⟨d, φ, u, φ', rfl, h0⟩

theorem RPf.ctPv {a : Nat}  :
    RPf E (ctF (pvC a)) := by
  unfold RPf; iterate 15 right
  left; exact ⟨a, rfl⟩

theorem RPf.ctZ   :
    RPf E (ctF zC) := by
  unfold RPf; iterate 16 right
  left; exact rfl

theorem RPf.ctS {w : Nat} (h0 : E (ctF w)) :
    RPf E (ctF (sC w)) := by
  unfold RPf; iterate 17 right
  left; exact ⟨w, rfl, h0⟩

theorem RPf.ctA {w : Nat} {u : Nat} (h0 : E (ctF w)) (h1 : E (ctF u)) :
    RPf E (ctF (aC w u)) := by
  unfold RPf; iterate 18 right
  left; exact ⟨w, u, rfl, h0, h1⟩

theorem RPf.ctM {w : Nat} {u : Nat} (h0 : E (ctF w)) (h1 : E (ctF u)) :
    RPf E (ctF (mC w u)) := by
  unfold RPf; iterate 19 right
  left; exact ⟨w, u, rfl, h0, h1⟩

theorem RPf.hyp {φ : Nat} {G : Nat}  :
    RPf E (pfF (cnsC φ G) φ) := by
  unfold RPf; iterate 20 right
  left; exact ⟨φ, G, rfl⟩

theorem RPf.weak {φ : Nat} {ψ : Nat} {G : Nat} (h0 : E (pfF G φ)) :
    RPf E (pfF (cnsC ψ G) φ) := by
  unfold RPf; iterate 21 right
  left; exact ⟨φ, ψ, G, rfl, h0⟩

theorem RPf.andI {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF G φ)) (h1 : E (pfF G ψ)) :
    RPf E (pfF G (andC φ ψ)) := by
  unfold RPf; iterate 22 right
  left; exact ⟨G, φ, ψ, rfl, h0, h1⟩

theorem RPf.andE₁ {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF G (andC φ ψ))) :
    RPf E (pfF G φ) := by
  unfold RPf; iterate 23 right
  left; exact ⟨G, φ, ψ, rfl, h0⟩

theorem RPf.andE₂ {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF G (andC φ ψ))) :
    RPf E (pfF G ψ) := by
  unfold RPf; iterate 24 right
  left; exact ⟨G, φ, ψ, rfl, h0⟩

theorem RPf.orI₁ {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF G φ)) :
    RPf E (pfF G (orC φ ψ)) := by
  unfold RPf; iterate 25 right
  left; exact ⟨G, φ, ψ, rfl, h0⟩

theorem RPf.orI₂ {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF G ψ)) :
    RPf E (pfF G (orC φ ψ)) := by
  unfold RPf; iterate 26 right
  left; exact ⟨G, φ, ψ, rfl, h0⟩

theorem RPf.orE {G : Nat} {φ : Nat} {ψ : Nat} {χ : Nat} (h0 : E (pfF G (orC φ ψ))) (h1 : E (pfF (cnsC φ G) χ)) (h2 : E (pfF (cnsC ψ G) χ)) :
    RPf E (pfF G χ) := by
  unfold RPf; iterate 27 right
  left; exact ⟨G, φ, ψ, χ, rfl, h0, h1, h2⟩

theorem RPf.impI {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF (cnsC φ G) ψ)) :
    RPf E (pfF G (impC φ ψ)) := by
  unfold RPf; iterate 28 right
  left; exact ⟨G, φ, ψ, rfl, h0⟩

theorem RPf.impE {G : Nat} {φ : Nat} {ψ : Nat} (h0 : E (pfF G (impC φ ψ))) (h1 : E (pfF G φ)) :
    RPf E (pfF G ψ) := by
  unfold RPf; iterate 29 right
  left; exact ⟨G, φ, ψ, rfl, h0, h1⟩

theorem RPf.botE {G : Nat} {φ : Nat} (h0 : E (pfF G botC)) :
    RPf E (pfF G φ) := by
  unfold RPf; iterate 30 right
  left; exact ⟨G, φ, rfl, h0⟩

theorem RPf.allI {G : Nat} {φ : Nat} {a : Nat} {φ' : Nat} (h0 : E (ofF 0 φ (pvC a) φ')) (h1 : E (pfF G φ')) (s0 : G < a) (s1 : φ < a) :
    RPf E (pfF G (allC φ)) := by
  unfold RPf; iterate 31 right
  left; exact ⟨G, φ, a, φ', rfl, h0, h1, s0, s1⟩

theorem RPf.ocI {φ : Nat} {w : Nat} {φ' : Nat} (h0 : E (ofF 0 φ w φ')) (h1 : E (ctF w)) :
    RPf E (ocF φ w φ') := by
  unfold RPf; iterate 32 right
  left; exact ⟨φ, w, φ', rfl, h0, h1⟩

theorem RPf.ioI {φ : Nat} {a : Nat} {φ₀ : Nat} {φa : Nat} {φs : Nat} (h0 : E (ofF 0 φ zC φ₀)) (h1 : E (ofF 0 φ (pvC a) φa)) (h2 : E (ofF 0 φ (sC (pvC a)) φs)) :
    RPf E (ioF φ a φ₀ φa φs) := by
  unfold RPf; iterate 33 right
  left; exact ⟨φ, a, φ₀, φa, φs, rfl, h0, h1, h2⟩

theorem RPf.eoI {φ : Nat} {w : Nat} {u : Nat} {φt : Nat} {φu : Nat} (h0 : E (ocF φ w φt)) (h1 : E (ocF φ u φu)) :
    RPf E (eoF φ w u φt φu) := by
  unfold RPf; iterate 34 right
  left; exact ⟨φ, w, u, φt, φu, rfl, h0, h1⟩

theorem RPf.allE {G : Nat} {φ : Nat} {u : Nat} {φ' : Nat} (h0 : E (pfF G (allC φ))) (h1 : E (ocF φ u φ')) :
    RPf E (pfF G φ') := by
  unfold RPf; iterate 35 right
  left; exact ⟨G, φ, u, φ', rfl, h0, h1⟩

theorem RPf.exI {G : Nat} {φ : Nat} {u : Nat} {φ' : Nat} (h0 : E (pfF G φ')) (h1 : E (ocF φ u φ')) :
    RPf E (pfF G (exC φ)) := by
  unfold RPf; iterate 36 right
  left; exact ⟨G, φ, u, φ', rfl, h0, h1⟩

theorem RPf.exE {G : Nat} {φ : Nat} {ψ : Nat} {a : Nat} {φ' : Nat} (h0 : E (pfF G (exC φ))) (h1 : E (ofF 0 φ (pvC a) φ')) (h2 : E (pfF (cnsC φ' G) ψ)) (s0 : G < a) (s1 : φ < a) (s2 : ψ < a) :
    RPf E (pfF G ψ) := by
  unfold RPf; iterate 37 right
  left; exact ⟨G, φ, ψ, a, φ', rfl, h0, h1, h2, s0, s1, s2⟩

theorem RPf.refl {G : Nat} {w : Nat}  :
    RPf E (pfF G (eqC w w)) := by
  unfold RPf; iterate 38 right
  left; exact ⟨G, w, rfl⟩

theorem RPf.eqSubst {G : Nat} {φ : Nat} {w : Nat} {u : Nat} {φt : Nat} {φu : Nat} (h0 : E (pfF G (eqC w u))) (h1 : E (eoF φ w u φt φu)) (h2 : E (pfF G φt)) :
    RPf E (pfF G φu) := by
  unfold RPf; iterate 39 right
  left; exact ⟨G, φ, w, u, φt, φu, rfl, h0, h1, h2⟩

theorem RPf.zeroNeSucc {G : Nat} {w : Nat} (h0 : E (pfF G (eqC zC (sC w)))) :
    RPf E (pfF G botC) := by
  unfold RPf; iterate 40 right
  left; exact ⟨G, w, rfl, h0⟩

theorem RPf.succInj {G : Nat} {w : Nat} {u : Nat} (h0 : E (pfF G (eqC (sC w) (sC u)))) :
    RPf E (pfF G (eqC w u)) := by
  unfold RPf; iterate 41 right
  left; exact ⟨G, w, u, rfl, h0⟩

theorem RPf.addZero {G : Nat} {w : Nat}  :
    RPf E (pfF G (eqC (aC w zC) w)) := by
  unfold RPf; iterate 42 right
  left; exact ⟨G, w, rfl⟩

theorem RPf.addSucc {G : Nat} {w : Nat} {u : Nat}  :
    RPf E (pfF G (eqC (aC w (sC u)) (sC (aC w u)))) := by
  unfold RPf; iterate 43 right
  left; exact ⟨G, w, u, rfl⟩

theorem RPf.mulZero {G : Nat} {w : Nat}  :
    RPf E (pfF G (eqC (mC w zC) zC)) := by
  unfold RPf; iterate 44 right
  left; exact ⟨G, w, rfl⟩

theorem RPf.mulSucc {G : Nat} {w : Nat} {u : Nat}  :
    RPf E (pfF G (eqC (mC w (sC u)) (aC (mC w u) w))) := by
  unfold RPf; iterate 45 right
  left; exact ⟨G, w, u, rfl⟩

theorem RPf.ind {G : Nat} {φ : Nat} {a : Nat} {φ₀ : Nat} {φa : Nat} {φs : Nat} (h0 : E (ioF φ a φ₀ φa φs)) (h1 : E (pfF G φ₀)) (h2 : E (pfF G (impC φa φs))) (s0 : G < a) (s1 : φ < a) :
    RPf E (pfF G (allC φ)) := by
  unfold RPf; iterate 46 right
  exact ⟨G, φ, a, φ₀, φa, φs, rfl, h0, h1, h2, s0, s1⟩

end Intro

/-! ## The rule formula and its meaning

Free variables: the table `(s, t)` as `3, 2`, the index `i` as `1`, the fact
`x` as `0`. -/

def JustPf : HA.Formula := fOrs (pfRules (lv 0) (lv 1) (lv 2) (lv 3)) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sat_JustPf (e : Nat → Nat) : sat e JustPf ↔ RPf (Below (e 3) (e 2) (e 1)) (e 0) := by
  simp [JustPf, pfRules, fOrs, fAnds, RPf, Below, sp, bvC, pvC, zC, sC, aC, mC, eqC, botC, andC,
    orC, impC, exC, allC, cnsC, otF, ofF, ctF, pfF, ocF, ioF, eoF]

theorem RPf.mono : Mono RPf := by
  intro E E' x hE
  unfold RPf
  mono_tac hE

/-! ## Provability -/

/-- `Pr(x)`: `x` codes an HA theorem. -/
def PrD (x : T) : F := build (pfP (pn 0) (pv x)) fun f d => HA.Formula.der JustPf (f d)

/-- `Pr` with its argument as variable `0`. -/
def Pr : HA.Formula := PrD (lv 0) 1

theorem sat_Pr (e : Nat → Nat) : sat e Pr ↔ DerSem RPf (pfF 0 (e 0)) := by
  simp [Pr, PrD, sat_der _ _ sat_JustPf, pfF, sp]

/-! ## Completeness: every coded proof is in some table -/

abbrev DP := Der RPf

theorem DP.mk (Ls : List Nat) (h : ∀ a ∈ Ls, DP a) {x : Nat} (hx : RPf (· ∈ Ls) x) : DP x :=
  Der.step RPf.mono Ls h hx

theorem m0 {a : Nat} {l : List Nat} : a ∈ a :: l := List.mem_cons_self
theorem m1 {a b : Nat} {l : List Nat} : b ∈ a :: b :: l := List.mem_cons_of_mem _ m0
theorem m2 {a b c : Nat} {l : List Nat} : c ∈ a :: b :: c :: l := List.mem_cons_of_mem _ m1
theorem m3 {a b c d : Nat} {l : List Nat} : d ∈ a :: b :: c :: d :: l := List.mem_cons_of_mem _ m2
theorem m4 {a b c d f : Nat} {l : List Nat} : f ∈ a :: b :: c :: d :: f :: l :=
  List.mem_cons_of_mem _ m3
theorem m5 {a b c d f g : Nat} {l : List Nat} : g ∈ a :: b :: c :: d :: f :: g :: l :=
  List.mem_cons_of_mem _ m4

theorem LT.code_bv (k : Nat) : (LT.bv k).code = bvC k := rfl
theorem LT.code_pv (a : Nat) : (LT.pv a).code = pvC a := rfl

theorem ot_complete : ∀ (w : LT) (d : Nat) (u : LT), DP (otF d w.code u.code (w.op d u).code)
  | .bv k, d, u => by
    by_cases h : k = d
    · subst h; simp only [LT.op, ite_true]
      exact DP.mk [] (by simp) RPf.otBvEq
    · simp only [LT.op, h, ite_false]
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · exact DP.mk [] (by simp) (RPf.otBvLt h')
      · exact DP.mk [] (by simp) (RPf.otBvGt h')
  | .pv a, d, u => DP.mk [] (by simp) RPf.otPv
  | .zero, d, u => DP.mk [] (by simp) RPf.otZ
  | .succ w, d, u => by
    have := ot_complete w d u
    exact DP.mk [_] (by simp [this]) (RPf.otS m0)
  | .add w₁ w₂, d, u => by
    have h₁ := ot_complete w₁ d u; have h₂ := ot_complete w₂ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.otA m0 m1)
  | .mul w₁ w₂, d, u => by
    have h₁ := ot_complete w₁ d u; have h₂ := ot_complete w₂ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.otM m0 m1)

theorem of_complete : ∀ (φ : LF) (d : Nat) (u : LT), DP (ofF d φ.code u.code (φ.op d u).code)
  | .eq w₁ w₂, d, u => by
    have h₁ := ot_complete w₁ d u; have h₂ := ot_complete w₂ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofEq m0 m1)
  | .bot, d, u => DP.mk [] (by simp) RPf.ofBot
  | .and φ ψ, d, u => by
    have h₁ := of_complete φ d u; have h₂ := of_complete ψ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofAnd m0 m1)
  | .or φ ψ, d, u => by
    have h₁ := of_complete φ d u; have h₂ := of_complete ψ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofOr m0 m1)
  | .imp φ ψ, d, u => by
    have h₁ := of_complete φ d u; have h₂ := of_complete ψ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofImp m0 m1)
  | .ex φ, d, u => by
    have h := of_complete φ (d + 1) u
    exact DP.mk [_] (by simp [h]) (RPf.ofEx m0)
  | .all φ, d, u => by
    have h := of_complete φ (d + 1) u
    exact DP.mk [_] (by simp [h]) (RPf.ofAll m0)

theorem ct_complete : ∀ (w : LT), w.closed → DP (ctF w.code)
  | .bv _, h => h.elim
  | .pv a, _ => DP.mk [] (by simp) RPf.ctPv
  | .zero, _ => DP.mk [] (by simp) RPf.ctZ
  | .succ w, h => by
    have := ct_complete w h
    exact DP.mk [_] (by simp [this]) (RPf.ctS m0)
  | .add w₁ w₂, h => by
    have h₁ := ct_complete w₁ h.1; have h₂ := ct_complete w₂ h.2
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ctA m0 m1)
  | .mul w₁ w₂, h => by
    have h₁ := ct_complete w₁ h.1; have h₂ := ct_complete w₂ h.2
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ctM m0 m1)

theorem DP.one {a x : Nat} (ha : DP a) (h : RPf (· = a) x) : DP x :=
  DP.mk [a] (by simp [ha]) (RPf.mono _ _ _ (by simp) h)
theorem DP.two {a b x : Nat} (ha : DP a) (hb : DP b) (h : RPf (fun y => y = a ∨ y = b) x) : DP x :=
  DP.mk [a, b] (by simp [ha, hb]) (RPf.mono _ _ _ (by simp) h)
theorem DP.three {a b c x : Nat} (ha : DP a) (hb : DP b) (hc : DP c)
    (h : RPf (fun y => y = a ∨ y = b ∨ y = c) x) : DP x :=
  DP.mk [a, b, c] (by simp [ha, hb, hc]) (RPf.mono _ _ _ (by simp) h)
theorem DP.five {a b c d f x : Nat} (ha : DP a) (hb : DP b) (hc : DP c) (hd : DP d) (hf : DP f)
    (h : RPf (fun y => y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = f) x) : DP x :=
  DP.mk [a, b, c, d, f] (by simp [ha, hb, hc, hd, hf]) (RPf.mono _ _ _ (by simp) h)
theorem DP.six {a b c d f g x : Nat} (ha : DP a) (hb : DP b) (hc : DP c) (hd : DP d) (hf : DP f)
    (hg : DP g) (h : RPf (fun y => y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = f ∨ y = g) x) : DP x :=
  DP.mk [a, b, c, d, f, g] (by simp [ha, hb, hc, hd, hf, hg]) (RPf.mono _ _ _ (by simp) h)

theorem oc_complete (φ : LF) (w : LT) (hw : w.closed) : DP (ocF φ.code w.code (φ.op 0 w).code) :=
  DP.two (of_complete φ 0 w) (ct_complete w hw) (RPf.ocI (.inl rfl) (.inr rfl))

theorem pf_complete {Γ : List LF} {φ : LF} (h : LPf Γ φ) : DP (pfF (ctxCode Γ) φ.code) := by
  induction h with
  | hyp => exact DP.mk [] (by simp) RPf.hyp
  | weak _ ih => exact DP.one ih (RPf.weak rfl)
  | andI _ _ ih₁ ih₂ => exact DP.two ih₁ ih₂ (RPf.andI (.inl rfl) (.inr rfl))
  | andE₁ _ ih => exact DP.one ih (RPf.andE₁ rfl)
  | andE₂ _ ih => exact DP.one ih (RPf.andE₂ rfl)
  | orI₁ _ ih => exact DP.one ih (RPf.orI₁ rfl)
  | orI₂ _ ih => exact DP.one ih (RPf.orI₂ rfl)
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    exact DP.three ih₁ ih₂ ih₃ (RPf.orE (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)))
  | impI _ ih => exact DP.one ih (RPf.impI rfl)
  | impE _ _ ih₁ ih₂ => exact DP.two ih₁ ih₂ (RPf.impE (.inl rfl) (.inr rfl))
  | botE _ ih => exact DP.one ih (RPf.botE rfl)
  | @allI Γ φ a _ hΓ hφ ih =>
    exact DP.two (of_complete φ 0 (.pv a)) ih (RPf.allI (.inl rfl) (.inr rfl) hΓ hφ)
  | @allE Γ φ s _ hs ih =>
    exact DP.two ih (oc_complete φ s hs) (RPf.allE (.inl rfl) (.inr rfl))
  | @exI Γ φ s _ hs ih =>
    exact DP.two ih (oc_complete φ s hs) (RPf.exI (.inl rfl) (.inr rfl))
  | @exE Γ φ ψ a _ _ hΓ hφ hψ ih₁ ih₂ =>
    exact DP.three ih₁ (of_complete φ 0 (.pv a)) ih₂
      (RPf.exE (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) hΓ hφ hψ)
  | refl => exact DP.mk [] (by simp) RPf.refl
  | @eqSubst Γ φ t u _ _ ht hu ih₁ ih₂ =>
    have he := DP.two (oc_complete φ t ht) (oc_complete φ u hu) (RPf.eoI (.inl rfl) (.inr rfl))
    exact DP.three ih₁ he ih₂ (RPf.eqSubst (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)))
  | zero_ne_succ _ ih => exact DP.one ih (RPf.zeroNeSucc rfl)
  | succ_inj _ ih => exact DP.one ih (RPf.succInj rfl)
  | add_zero => exact DP.mk [] (by simp) RPf.addZero
  | add_succ => exact DP.mk [] (by simp) RPf.addSucc
  | mul_zero => exact DP.mk [] (by simp) RPf.mulZero
  | mul_succ => exact DP.mk [] (by simp) RPf.mulSucc
  | @ind Γ φ a _ _ hΓ hφ ih₁ ih₂ =>
    have hi := DP.three (of_complete φ 0 .zero) (of_complete φ 0 (.pv a))
      (of_complete φ 0 (.succ (.pv a))) (RPf.ioI (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)))
    exact DP.three hi ih₁ ih₂ (RPf.ind (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) hΓ hφ)

/-- **Completeness of `Pr`**: it holds of the code of every HA theorem. -/
theorem pr_complete {φ : HA.Formula} (h : HA.Proves [] φ) :
    DerSem RPf (pfF 0 (encF (fun _ => 0) 0 φ).code) :=
  Der.sem RPf.mono (pf_complete (LPf.of_proves h))

end PC
