import PeanoPlaying.PfRules

/-!
# Σ₁-completeness, and the first derivability condition

* `S1`: Σ₁ formulas, built from `=`, `⊥`, `∧`, `∨`, `∃` and bounded `∀x < b`
  (with `b` not mentioning `x`); `s1Check` decides a sufficient condition.
* `s1_complete`: a true Σ₁ formula, with its free variables read as
  numerals, is provable in HA.
* `D1`: if `HA ⊢ φ` then `HA ⊢ Pr(⌜φ⌝)`, with `⌜φ⌝` the numeral of the
  code of `φ`.
-/

namespace PC

open HA Rz

/-! ## Numerals -/

theorem num_subst (τ : Nat → Tm) : ∀ n, (Tm.num n).subst τ = Tm.num n
  | 0 => rfl
  | n + 1 => by simp only [Tm.num, Tm.subst, num_subst τ n]

theorem eval_num (e : Nat → Nat) : ∀ n, eval e (Tm.num n) = n
  | 0 => rfl
  | n + 1 => by simp only [Tm.num, eval, eval_num e n]

section Num
variable {Γ : List Formula}

theorem Proves.add_num (m : Nat) : ∀ n, Γ ⊢ₕ (Tm.add (Tm.num m) (Tm.num n) ≐ Tm.num (m + n))
  | 0 => Proves.add_zero
  | n + 1 => Proves.trans Proves.add_succ (Proves.cong_succ (Proves.add_num m n))

theorem Proves.mul_num (m : Nat) : ∀ n, Γ ⊢ₕ (Tm.mul (Tm.num m) (Tm.num n) ≐ Tm.num (m * n))
  | 0 => Proves.mul_zero
  | n + 1 => Proves.trans Proves.mul_succ
      (Proves.trans (Proves.cong_add (Proves.mul_num m n) Proves.refl) (Proves.add_num (m * n) m))

/-- Read the free variables as numerals. -/
def numσ (e : Nat → Nat) : Nat → Tm := fun k => Tm.num (e k)

/-- Closed terms evaluate. -/
theorem Proves.tm_eval (e : Nat → Nat) : ∀ t : Tm, Γ ⊢ₕ (t.subst (numσ e) ≐ Tm.num (eval e t))
  | .var k => Proves.refl
  | .zero => Proves.refl
  | .succ t => Proves.cong_succ (Proves.tm_eval e t)
  | .add t u => Proves.trans (Proves.cong_add (Proves.tm_eval e t) (Proves.tm_eval e u))
      (Proves.add_num _ _)
  | .mul t u => Proves.trans (Proves.cong_mul (Proves.tm_eval e t) (Proves.tm_eval e u))
      (Proves.mul_num _ _)

end Num

theorem subst_numσ (e : Nat → Nat) (τ : Nat → Tm) (t : Tm) :
    (t.subst (numσ e)).subst τ = t.subst (numσ e) := by
  rw [Tm.subst_comp]; congr 1; funext k; exact num_subst τ _

/-! ## Σ₁ formulas -/

inductive S1 : Formula → Prop where
  | eq (a b : Tm) : S1 (a ≐ b)
  | bot : S1 ⊥'
  | and {φ ψ} : S1 φ → S1 ψ → S1 (φ ⋏ ψ)
  | or {φ ψ} : S1 φ → S1 ψ → S1 (φ ⋎ ψ)
  | ex {φ} : S1 φ → S1 (∃' φ)
  | ball {φ} (b : Tm) : S1 φ →
      S1 (∀' (∃' (Tm.add (Tm.var 1) (Tm.succ (Tm.var 0)) ≐ Tm.lift (Tm.lift b)) ⊃ φ))

/-- No variable `0` or `1`. -/
def no01 : Tm → Bool
  | .var k => 2 ≤ k
  | .zero => true
  | .succ t => no01 t
  | .add t u => no01 t && no01 u
  | .mul t u => no01 t && no01 u

def down2 : Tm → Tm
  | .var k => .var (k - 2)
  | .zero => .zero
  | .succ t => .succ (down2 t)
  | .add t u => .add (down2 t) (down2 u)
  | .mul t u => .mul (down2 t) (down2 u)

theorem down2_spec : ∀ t : Tm, no01 t = true → Tm.lift (Tm.lift (down2 t)) = t
  | .var k, h => by
    simp only [no01, decide_eq_true_eq] at h
    show Tm.var (k - 2 + 1 + 1) = Tm.var k
    congr 1; omega
  | .zero, _ => rfl
  | .succ t, h => by
    simp only [no01] at h
    show Tm.succ (Tm.lift (Tm.lift (down2 t))) = _
    rw [down2_spec t h]
  | .add t u, h => by
    simp only [no01, Bool.and_eq_true] at h
    show Tm.add (Tm.lift (Tm.lift (down2 t))) (Tm.lift (Tm.lift (down2 u))) = _
    rw [down2_spec t h.1, down2_spec u h.2]
  | .mul t u, h => by
    simp only [no01, Bool.and_eq_true] at h
    show Tm.mul (Tm.lift (Tm.lift (down2 t))) (Tm.lift (Tm.lift (down2 u))) = _
    rw [down2_spec t h.1, down2_spec u h.2]

def s1Check : Formula → Bool
  | .eq _ _ => true
  | .bot => true
  | .and φ ψ => s1Check φ && s1Check ψ
  | .or φ ψ => s1Check φ && s1Check ψ
  | .ex φ => s1Check φ
  | .all (.imp (.ex (.eq (.add (.var 1) (.succ (.var 0))) c)) φ) => no01 c && s1Check φ
  | _ => false

theorem s1Check_sound (φ : Formula) (h : s1Check φ = true) : S1 φ := by
  fun_induction s1Check φ with
  | case1 a b => exact .eq a b
  | case2 => exact .bot
  | case3 φ ψ ih₁ ih₂ =>
    simp only [Bool.and_eq_true] at h; exact .and (ih₁ h.1) (ih₂ h.2)
  | case4 φ ψ ih₁ ih₂ =>
    simp only [Bool.and_eq_true] at h; exact .or (ih₁ h.1) (ih₂ h.2)
  | case5 φ ih => exact .ex (ih h)
  | case6 c φ ih =>
    simp only [Bool.and_eq_true] at h
    have := S1.ball (down2 c) (ih h.2)
    rwa [down2_spec c h.1] at this
  | case7 => exact absurd h (by simp)

/-! ## Completeness -/

section Complete

theorem up_numσ_inst (e : Nat → Nat) (n : Nat) (φ : Formula) :
    (φ.subst (Tm.up (numσ e))).inst (Tm.num n) = φ.subst (numσ (scons n e)) := by
  rw [Formula.inst, Formula.subst_comp]
  congr 1; funext k
  cases k with
  | zero => rfl
  | succ k =>
    show ((Tm.num (e k)).subst Tm.shift).subst (Tm.inst (Tm.num n)) = Tm.num (e k)
    rw [num_subst, num_subst]

theorem up_shift_inst_var (φ : Formula) :
    (φ.subst (Tm.up Tm.shift)).inst (Tm.var 0) = φ := by
  rw [Formula.inst, Formula.subst_comp]
  conv => rhs; rw [← Formula.subst_var φ]
  congr 1; funext k
  cases k <;> rfl

theorem up_shift_inst_num (e : Nat → Nat) (n : Nat) (φ : Formula) :
    ((φ.subst (Tm.up (numσ e))).subst (Tm.up Tm.shift)).inst (Tm.num n) =
      φ.subst (numσ (scons n e)) := by
  rw [Formula.inst, Formula.subst_comp, Formula.subst_comp]
  congr 1; funext k
  cases k with
  | zero => rfl
  | succ k =>
    show ((Tm.num (e k)).subst Tm.shift).subst (Tm.comp (Tm.up Tm.shift) (Tm.inst (Tm.num n))) =
      Tm.num (e k)
    rw [num_subst, num_subst]

/-- Bounded universals over numerals. -/
theorem ball_cases (e : Nat → Nat) (φ : Formula) :
    ∀ N, (∀ n < N, Proves [] (φ.subst (numσ (scons n e)))) →
      Proves [Formula.lt (Tm.var 0) (Tm.num N)] (φ.subst (Tm.up (numσ e)))
  | 0, _ => Proves.lt_zero (Proves.hyp List.mem_cons_self)
  | N + 1, h => by
    refine Proves.lt_split (Proves.hyp List.mem_cons_self) ?_ ?_
    · refine Proves.weaken (ball_cases e φ N (fun n hn => h n (by omega))) ?_
      intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ ⊢; exact Or.inl hχ
    · have h₁ := (h N (by omega)).ofNil (Γ := [Tm.var 0 ≐ Tm.num N,
        Formula.lt (Tm.var 0) (Tm.num (N + 1))])
      rw [← up_shift_inst_num e N φ] at h₁
      have h₂ := Proves.eqSubst (Proves.symm (Proves.hyp List.mem_cons_self)) h₁
      rwa [up_shift_inst_var] at h₂

theorem s1_complete {φ : Formula} (hφ : S1 φ) : ∀ e, sat e φ → Proves [] (φ.subst (numσ e)) := by
  induction hφ with
  | eq a b =>
    intro e h
    have h' : eval e a = eval e b := h
    refine Proves.trans (Proves.tm_eval e a) ?_
    rw [h']; exact Proves.symm (Proves.tm_eval e b)
  | bot => intro e h; exact h.elim
  | and _ _ ih₁ ih₂ => intro e h; exact Proves.andI (ih₁ e h.1) (ih₂ e h.2)
  | or _ _ ih₁ ih₂ =>
    intro e h
    rcases h with h | h
    · exact Proves.orI₁ (ih₁ e h)
    · exact Proves.orI₂ (ih₂ e h)
  | @ex φ _ ih =>
    intro e h
    obtain ⟨n, hn⟩ := h
    refine Proves.exI (t := Tm.num n) ?_
    rw [up_numσ_inst]; exact ih _ hn
  | @ball φ b _ ih =>
    intro e h
    have hb : ∀ n, n < eval e b → sat (scons n e) φ := by
      intro n hn
      apply h n
      refine ⟨eval e b - n - 1, ?_⟩
      show eval _ (Tm.add (Tm.var 1) (Tm.succ (Tm.var 0))) = eval _ (Tm.lift (Tm.lift b))
      rw [eval_lift, eval_lift]
      simp only [eval, scons_succ, scons_zero]; omega
    have hc := ball_cases e φ (eval e b) (fun n hn => ih _ (hb n hn))
    have key : Formula.subst (numσ e)
        (∀' (∃' (Tm.add (Tm.var 1) (Tm.succ (Tm.var 0)) ≐ Tm.lift (Tm.lift b)) ⊃ φ)) =
        ∀' (Formula.lt (Tm.var 0) (b.subst (numσ e)) ⊃ φ.subst (Tm.up (numσ e))) := by
      have hl : Tm.lift (b.subst (numσ e)) = b.subst (numσ e) := subst_numσ e _ b
      simp only [Formula.subst, Formula.lt, Tm.subst, Tm.up_zero, Tm.up_succ, Tm.lift_subst_up,
        hl, Tm.lift_var]
      rfl
    rw [key]
    refine Proves.allI (Proves.impI ?_)
    simp only [List.map_nil]
    refine Proves.cut (Proves.lt_congr (a' := Tm.var 0) (b' := Tm.num (eval e b))
      (Proves.hyp List.mem_cons_self) Proves.refl (Proves.tm_eval e b)) ?_
    refine Proves.weaken hc ?_
    intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ ⊢; exact Or.inl hχ

end Complete

/-! ## The first derivability condition -/

theorem s1_Pr : S1 Pr := s1Check_sound _ (by decide)

/-- `Pr` only depends on variable `0`. -/
theorem Pr_subst_congr {σ τ : Nat → Tm} (h : σ 0 = τ 0) : Pr.subst σ = Pr.subst τ := by
  simp [Pr, PrD, D.pfP, DSL.fP, DSL.tN, DSL.tZ, DSL.tS, DSL.tAdd, DSL.tMul, DSL.lv, Tm.subst,
    h, Formula.subst, Tm.lift, Tm.up]

/-- **D1**: if `HA ⊢ φ` then `HA ⊢ Pr(⌜φ⌝)`, with `⌜φ⌝` the numeral of the
code of `φ`. (The numeral is never computed: it is far too large.) -/
theorem D1 {φ : Formula} (h : [] ⊢ₕ φ) :
    [] ⊢ₕ Pr.inst (Tm.num (encF (fun _ => 0) 0 φ).code) := by
  let n := (encF (fun _ => 0) 0 φ).code
  have hs : sat (scons n (fun _ => 0)) Pr := by
    rw [sat_Pr]; exact pr_complete h
  have hp := s1_complete s1_Pr _ hs
  rwa [Pr_subst_congr (σ := numσ (scons n fun _ => 0)) (τ := Tm.inst (Tm.num n)) rfl] at hp

end PC
