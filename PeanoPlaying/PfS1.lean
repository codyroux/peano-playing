import PeanoPlaying.PfShift
import PeanoPlaying.Sigma1

/-!
# The bundle is Σ₁

`S1` is closed under substitution; `der J f` is Σ₁ when the rule formula `J`
is; `buildF p k` is Σ₁ for every pattern `p` when the continuation is. With the
tables of the codes (`JustPf`, `JustLC`, `JustSU`, `JustRC`) checked by
`s1Check`, every formula built from code facts is Σ₁.
-/

namespace PC
open HA Rz Rz.DSL D PT

theorem S1_subst {φ : Formula} (h : S1 φ) : ∀ σ : Nat → Tm, S1 (φ.subst σ) := by
  induction h with
  | eq a b => intro σ; exact .eq _ _
  | bot => intro σ; exact .bot
  | and _ _ ih₁ ih₂ => intro σ; exact .and (ih₁ σ) (ih₂ σ)
  | or _ _ ih₁ ih₂ => intro σ; exact .or (ih₁ σ) (ih₂ σ)
  | ex _ ih => intro σ; exact .ex (ih _)
  | ball b _ ih =>
    intro σ
    have := S1.ball (b.subst σ) (ih (Tm.up σ))
    simpa only [Formula.subst, Tm.subst, Tm.up_zero, Tm.up_succ, Tm.lift_subst_up, Tm.lift_var,
      Tm.shift_apply] using this

theorem S1_lt (a b : Tm) : S1 (Formula.lt a b) := .ex (.eq _ _)

theorem S1_mod (s m x : Tm) : S1 (Formula.mod s m x) := .ex (.and (.eq _ _) (S1_lt _ _))

theorem S1_beta (s t i x : Tm) : S1 (Formula.beta s t i x) := S1_mod _ _ _

theorem S1_fe (s t i y : Tm) : S1 (Formula.fe s t i y) := .ex (.and (S1_lt _ _) (S1_beta _ _ _ _))

theorem S1_tab {J : Formula} (hJ : S1 J) (s t n : Tm) : S1 (Formula.tab J s t n) := by
  have := S1.ball n (.ex (.and (S1_beta (Tm.lift (Tm.lift s)) (Tm.lift (Tm.lift t)) (.var 1) (.var 0))
    (S1_subst hJ (HA.ruleσ (Tm.lift (Tm.lift s)) (Tm.lift (Tm.lift t)) (.var 1) (.var 0)))))
  simpa only [Formula.tab, Formula.lt, Formula.rule, Tm.lift_var] using this

theorem S1_der {J : Formula} (hJ : S1 J) (f : Tm) : S1 (Formula.der J f) :=
  .ex (.ex (.ex (.and (S1_fe _ _ _ _) (S1_tab hJ _ _ _))))

/-- Patterns: `buildF p k` is Σ₁ when the continuation is. -/
theorem S1_buildF : ∀ (p : PT) (k : T → F), (∀ y d, S1 (k y d)) → ∀ d, S1 (buildF p k d)
  | .v a, _, hk, d => hk a d
  | .n _, _, hk, d => hk _ d
  | .s a, _, hk, d => S1_buildF a _ (fun _ d => hk _ d) d
  | .p a b, _, hk, d => S1_buildF a _ (fun _ d => S1_buildF b _
      (fun _ _ => .ex (.and (.eq _ _) (hk _ _))) d) d

theorem S1_fIsF (x : T) (p : PT) (d : Nat) : S1 (fIsF x p d) := S1_buildF p _ (fun _ _ => .eq _ _) d

set_option maxRecDepth 100000 in
theorem S1_JustPf : S1 JustPf := s1Check_sound _ (by decide)
set_option maxRecDepth 100000 in
theorem S1_JustLC : S1 JustLC := s1Check_sound _ (by decide)
set_option maxRecDepth 100000 in
theorem S1_JustSU : S1 JustSU := s1Check_sound _ (by decide)
set_option maxRecDepth 100000 in
theorem S1_JustRC : S1 JustRC := s1Check_sound _ (by decide)

end PC
