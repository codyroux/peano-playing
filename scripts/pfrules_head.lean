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

