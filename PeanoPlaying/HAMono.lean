import PeanoPlaying.HACRT

/-!
# Monotonicity of rule formulas

A rule formula `J` has free variables `x, i, t, s` (`0, 1, 2, 3`), and
mentions the table `(s, t)` and index `i` only through premises
`fe s t i y`: "`y` occurs in the table below `i`". Then `J` is monotone:
if every premise visible in `(s, t)` below `i` is visible in `(s', t')` below
`i'`, then `J(s, t, i, x) ⊃ J(s', t', i', x)`.

`monoCheck` recognizes such formulas syntactically, and `mono_sound` proves
the monotonicity derivation for every formula it accepts.
-/

namespace HA

open Tm Formula

/-- `y` occurs in the table `(s, t)` below `i`: `∃j < i. β(s, t, j) = y`. -/
def Formula.fe (s t i y : Tm) : Formula :=
  ∃' (Formula.lt (var 0) (Tm.lift i) ⋏ Formula.beta (Tm.lift s) (Tm.lift t) (var 0) (Tm.lift y))

@[simp, ha_simps] theorem Formula.fe_subst (s t i y : Tm) (σ : Nat → Tm) :
    (Formula.fe s t i y).subst σ = Formula.fe (s.subst σ) (t.subst σ) (i.subst σ) (y.subst σ) := by
  simp only [Formula.fe, Formula.subst, Formula.lt_subst, Formula.beta_subst, Tm.subst,
    Tm.lift_subst_up, Tm.up_zero]

/-- Every premise visible in `(s, t)` below `i` is visible in `(s', t')` below `i'`. -/
def Formula.emb (s t i s' t' i' : Tm) : Formula :=
  ∀' (Formula.fe (Tm.lift s) (Tm.lift t) (Tm.lift i) (var 0) ⊃
    Formula.fe (Tm.lift s') (Tm.lift t') (Tm.lift i') (var 0))

@[simp, ha_simps] theorem Formula.emb_subst (s t i s' t' i' : Tm) (σ : Nat → Tm) :
    (Formula.emb s t i s' t' i').subst σ = Formula.emb (s.subst σ) (t.subst σ) (i.subst σ)
      (s'.subst σ) (t'.subst σ) (i'.subst σ) := by
  simp only [Formula.emb, Formula.subst, Formula.fe_subst, Tm.subst, Tm.lift_subst_up, Tm.up_zero]

/-! ## Avoiding a range of variables -/

/-- No variable in `[lo, hi]` occurs. -/
def Tm.avoid (lo hi : Nat) : Tm → Bool
  | var k => !(lo ≤ k && k ≤ hi)
  | zero => true
  | succ a => a.avoid lo hi
  | add a b => a.avoid lo hi && b.avoid lo hi
  | mul a b => a.avoid lo hi && b.avoid lo hi

def Formula.avoid : Nat → Nat → Formula → Bool
  | lo, hi, eq a b => a.avoid lo hi && b.avoid lo hi
  | _, _, bot => true
  | lo, hi, and φ ψ => φ.avoid lo hi && ψ.avoid lo hi
  | lo, hi, or φ ψ => φ.avoid lo hi && ψ.avoid lo hi
  | lo, hi, imp φ ψ => φ.avoid lo hi && ψ.avoid lo hi
  | lo, hi, ex φ => φ.avoid (lo + 1) (hi + 1)
  | lo, hi, all φ => φ.avoid (lo + 1) (hi + 1)

theorem Tm.subst_avoid {lo hi : Nat} {σ σ' : Nat → Tm} (hσ : ∀ k, k < lo ∨ hi < k → σ k = σ' k) :
    ∀ a : Tm, a.avoid lo hi = true → a.subst σ = a.subst σ'
  | var k, h => by
    simp only [Tm.avoid, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Nat.not_le] at h
    exact hσ k (by omega)
  | zero, _ => rfl
  | succ a, h => by simp only [Tm.avoid] at h; simp only [Tm.subst, Tm.subst_avoid hσ a h]
  | add a b, h => by
    simp only [Tm.avoid, Bool.and_eq_true] at h
    simp only [Tm.subst, Tm.subst_avoid hσ a h.1, Tm.subst_avoid hσ b h.2]
  | mul a b, h => by
    simp only [Tm.avoid, Bool.and_eq_true] at h
    simp only [Tm.subst, Tm.subst_avoid hσ a h.1, Tm.subst_avoid hσ b h.2]

theorem Formula.subst_avoid : ∀ (φ : Formula) {lo hi : Nat} {σ σ' : Nat → Tm},
    (∀ k, k < lo ∨ hi < k → σ k = σ' k) → φ.avoid lo hi = true → φ.subst σ = φ.subst σ'
  | eq a b, _, _, _, _, hσ, h => by
    simp only [Formula.avoid, Bool.and_eq_true] at h
    simp only [Formula.subst, Tm.subst_avoid hσ a h.1, Tm.subst_avoid hσ b h.2]
  | bot, _, _, _, _, _, _ => rfl
  | and φ ψ, _, _, _, _, hσ, h => by
    simp only [Formula.avoid, Bool.and_eq_true] at h
    simp only [Formula.subst, Formula.subst_avoid φ hσ h.1, Formula.subst_avoid ψ hσ h.2]
  | or φ ψ, _, _, _, _, hσ, h => by
    simp only [Formula.avoid, Bool.and_eq_true] at h
    simp only [Formula.subst, Formula.subst_avoid φ hσ h.1, Formula.subst_avoid ψ hσ h.2]
  | imp φ ψ, _, _, _, _, hσ, h => by
    simp only [Formula.avoid, Bool.and_eq_true] at h
    simp only [Formula.subst, Formula.subst_avoid φ hσ h.1, Formula.subst_avoid ψ hσ h.2]
  | ex φ, lo, hi, σ, σ', hσ, h => by
    simp only [Formula.avoid] at h
    simp only [Formula.subst]
    rw [Formula.subst_avoid φ (lo := lo + 1) (hi := hi + 1) ?_ h]
    intro k hk
    rcases k with _ | k
    · rfl
    · simp only [Tm.up_succ]; rw [hσ k (by omega)]
  | all φ, lo, hi, σ, σ', hσ, h => by
    simp only [Formula.avoid] at h
    simp only [Formula.subst]
    rw [Formula.subst_avoid φ (lo := lo + 1) (hi := hi + 1) ?_ h]
    intro k hk
    rcases k with _ | k
    · rfl
    · simp only [Tm.up_succ]; rw [hσ k (by omega)]

/-! ## The checker -/

/-- Lower all variables by two. -/
def Tm.unlift2 : Tm → Tm
  | var k => var (k - 2)
  | zero => zero
  | succ a => succ a.unlift2
  | add a b => add a.unlift2 b.unlift2
  | mul a b => mul a.unlift2 b.unlift2

/-- At depth `n` below the root of the rule, `s, t, i` are the variables
`n + 3, n + 2, n + 1`. Recognize a premise `fe s t i u`, with `u` free of them. -/
def isPrem (n : Nat) : Formula → Bool
  | φ@(Formula.ex (Formula.and _ (Formula.ex (Formula.and (Formula.eq _ (Tm.add _ Y)) _)))) =>
    φ == Formula.fe (var (n + 3)) (var (n + 2)) (var (n + 1)) Y.unlift2 &&
      Y.unlift2.avoid (n + 1) (n + 3)
  | _ => false

theorem isPrem_spec {n : Nat} {φ : Formula} (h : isPrem n φ = true) :
    ∃ u, φ = Formula.fe (var (n + 3)) (var (n + 2)) (var (n + 1)) u ∧
      u.avoid (n + 1) (n + 3) = true := by
  unfold isPrem at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, h.1, h.2⟩
  · exact absurd h (by simp)

def monoBase (n : Nat) (φ : Formula) : Bool := φ.avoid (n + 1) (n + 3) || isPrem n φ

def monoCheck : Nat → Formula → Bool
  | n, Formula.ex φ => monoBase n (Formula.ex φ) || monoCheck (n + 1) φ
  | n, Formula.and φ ψ => monoBase n (Formula.and φ ψ) || (monoCheck n φ && monoCheck n ψ)
  | n, Formula.or φ ψ => monoBase n (Formula.or φ ψ) || (monoCheck n φ && monoCheck n ψ)
  | n, φ => monoBase n φ

/-! ## Soundness -/

/-- The hypotheses of monotonicity at depth `n`: `σ, σ'` agree except at
`s, t, i`, and premises transfer from `σ`'s table to `σ'`'s. -/
structure MonoHyp (Γ : List Formula) (n : Nat) (σ σ' : Nat → Tm) : Prop where
  agree : ∀ k, k < n + 1 ∨ n + 3 < k → σ k = σ' k
  emb : Proves Γ (Formula.emb (σ (n + 3)) (σ (n + 2)) (σ (n + 1))
    (σ' (n + 3)) (σ' (n + 2)) (σ' (n + 1)))

theorem MonoHyp.up {Γ : List Formula} {n : Nat} {σ σ' : Nat → Tm} (h : MonoHyp Γ n σ σ')
    (φ : Formula) : MonoHyp (φ :: Γ.map Formula.lift) (n + 1) (Tm.up σ) (Tm.up σ') where
  agree k hk := by
    rcases k with _ | k
    · rfl
    · simp only [Tm.up_succ]; rw [h.agree k (by omega)]
  emb := by
    have := h.emb.under (ψ := φ)
    simp only [Formula.lift, Formula.emb_subst] at this
    simpa only [Tm.up_succ] using this

theorem monoBase_sound {Γ : List Formula} {n : Nat} {σ σ' : Nat → Tm} {φ : Formula}
    (hc : monoBase n φ = true) (hm : MonoHyp Γ n σ σ') (h : Proves Γ (φ.subst σ)) :
    Proves Γ (φ.subst σ') := by
  unfold monoBase at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · rwa [← Formula.subst_avoid φ hm.agree hc]
  · obtain ⟨u, rfl, hu⟩ := isPrem_spec hc
    simp only [Formula.fe_subst, Tm.subst] at h ⊢
    rw [← Tm.subst_avoid hm.agree u hu]
    have e := hm.emb.inst1 (u.subst σ)
    simp only [Formula.emb, Formula.inst, Formula.subst, Formula.fe_subst, Tm.subst,
      Tm.lift_subst_up, Tm.up_zero, Tm.inst_apply, Tm.scons_zero', Tm.lift_subst_inst] at e
    exact Proves.impE e h

theorem mono_sound : ∀ (φ : Formula) {Γ : List Formula} {n : Nat} {σ σ' : Nat → Tm},
    monoCheck n φ = true → MonoHyp Γ n σ σ' → Proves Γ (φ.subst σ) → Proves Γ (φ.subst σ')
  | Formula.ex φ, Γ, n, σ, σ', hc, hm, h => by
    unfold monoCheck at hc
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact monoBase_sound hc hm h
    · simp only [Formula.subst] at h ⊢
      refine Proves.exE h ?_
      have ih := mono_sound φ hc (hm.up (φ.subst (Tm.up σ))) (Proves.hyp List.mem_cons_self)
      refine Proves.exI (t := var 0) ?_
      refine Proves.cast ih ?_
      simp only [Formula.lift, Formula.inst, Formula.subst, Formula.subst_comp]
      apply Formula.subst_congr; intro k
      simp only [Tm.comp_apply, Tm.subst_comp]
      rw [Tm.subst_ext (σ := Tm.comp (Tm.up Tm.shift) (Tm.inst (var 0))) (τ := Tm.var)
        (by intro k; rcases k with _ | k <;> rfl), Tm.subst_var]
  | Formula.and φ ψ, Γ, n, σ, σ', hc, hm, h => by
    unfold monoCheck at hc
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact monoBase_sound hc hm h
    · simp only [Bool.and_eq_true] at hc
      simp only [Formula.subst] at h ⊢
      exact .andI (mono_sound φ hc.1 hm (.andE₁ h)) (mono_sound ψ hc.2 hm (.andE₂ h))
  | Formula.or φ ψ, Γ, n, σ, σ', hc, hm, h => by
    unfold monoCheck at hc
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact monoBase_sound hc hm h
    · simp only [Bool.and_eq_true] at hc
      simp only [Formula.subst] at h ⊢
      refine Proves.orE h (.orI₁ ?_) (.orI₂ ?_)
      · exact mono_sound φ hc.1 ⟨hm.agree, hm.emb.wk⟩ (Proves.hyp List.mem_cons_self)
      · exact mono_sound ψ hc.2 ⟨hm.agree, hm.emb.wk⟩ (Proves.hyp List.mem_cons_self)
  | Formula.eq a b, _, _, _, _, hc, hm, h => monoBase_sound hc hm h
  | Formula.bot, _, _, _, _, hc, hm, h => monoBase_sound hc hm h
  | Formula.imp φ ψ, _, _, _, _, hc, hm, h => monoBase_sound hc hm h
  | Formula.all φ, _, _, _, _, hc, hm, h => monoBase_sound hc hm h

end HA
