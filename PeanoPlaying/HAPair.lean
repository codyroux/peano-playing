import PeanoPlaying.HAOrder

/-!
# Cantor pairing in HA

`pair a b z` is the HA formula `z + z = (a+b)·S(a+b) + (b+b)`, the formula
`DSL.fP` used by the encodings. We prove inside HA that it is total,
functional, injective and surjective, and that the components are bounded
by the pair.
-/

namespace HA

open Tm Formula

/-! ## Substitution in derivations -/

theorem Tm.subst_ext {σ τ : Nat → Tm} (h : ∀ k, σ k = τ k) (t : Tm) : t.subst σ = t.subst τ := by
  rw [show σ = τ from funext h]

theorem Formula.lift_subst_up' (φ : Formula) (σ : Nat → Tm) :
    (Formula.lift φ).subst (Tm.up σ) = Formula.lift (φ.subst σ) := by
  simp only [Formula.lift, Formula.subst_comp]; rfl

theorem Formula.inst_subst (φ : Formula) (t : Tm) (σ : Nat → Tm) :
    (φ.inst t).subst σ = (φ.subst (Tm.up σ)).inst (t.subst σ) := by
  simp only [Formula.inst, Formula.subst_comp]
  apply Formula.subst_congr; intro k
  rcases k with _ | k
  · rfl
  · show σ k = ((σ k).subst Tm.shift).subst _
    rw [Tm.subst_comp]; exact (Tm.subst_var _).symm

theorem Formula.succInst_subst (φ : Formula) (σ : Nat → Tm) :
    (φ.succInst).subst (Tm.up σ) = (φ.subst (Tm.up σ)).succInst := by
  simp only [Formula.succInst, Formula.subst_comp]
  apply Formula.subst_congr; intro k
  rcases k with _ | k
  · rfl
  · show (σ k).subst Tm.shift = ((σ k).subst Tm.shift).subst _
    rw [Tm.subst_comp]; rfl

/-- Substitution in derivations. -/
theorem Proves.subst {Γ : List Formula} {φ : Formula} (h : Γ ⊢ₕ φ) :
    ∀ σ : Nat → Tm, Proves (Γ.map (Formula.subst σ)) (φ.subst σ) := by
  have hmap : ∀ (Γ : List Formula) (σ : Nat → Tm),
      (Γ.map Formula.lift).map (Formula.subst (Tm.up σ)) = (Γ.map (Formula.subst σ)).map Formula.lift := by
    intro Γ σ; simp only [List.map_map]; congr 1; funext φ; exact Formula.lift_subst_up' φ σ
  induction h with
  | hyp hm => intro σ; exact .hyp (List.mem_map_of_mem hm)
  | andI _ _ ih₁ ih₂ => intro σ; exact .andI (ih₁ σ) (ih₂ σ)
  | andE₁ _ ih => intro σ; exact .andE₁ (ih σ)
  | andE₂ _ ih => intro σ; exact .andE₂ (ih σ)
  | orI₁ _ ih => intro σ; exact .orI₁ (ih σ)
  | orI₂ _ ih => intro σ; exact .orI₂ (ih σ)
  | orE _ _ _ ih ih₁ ih₂ => intro σ; exact .orE (ih σ) (ih₁ σ) (ih₂ σ)
  | impI _ ih => intro σ; exact .impI (ih σ)
  | impE _ _ ih₁ ih₂ => intro σ; exact .impE (ih₁ σ) (ih₂ σ)
  | botE _ ih => intro σ; exact .botE (ih σ)
  | @allI Γ φ _ ih =>
    intro σ
    have := ih (Tm.up σ)
    rw [hmap] at this
    exact .allI this
  | @allE Γ φ t _ ih =>
    intro σ; rw [Formula.inst_subst]; exact .allE (ih σ)
  | @exI Γ φ t _ ih =>
    intro σ; have := ih σ; rw [Formula.inst_subst] at this; exact .exI this
  | @exE Γ φ ψ _ _ ih₁ ih₂ =>
    intro σ
    have := ih₂ (Tm.up σ)
    rw [List.map_cons, hmap, Formula.lift_subst_up'] at this
    exact .exE (ih₁ σ) this
  | refl => intros; exact .refl
  | @eqSubst Γ t u φ _ _ ih₁ ih₂ =>
    intro σ; have := ih₂ σ; rw [Formula.inst_subst] at this ⊢; exact .eqSubst (ih₁ σ) this
  | zero_ne_succ _ ih => intro σ; exact .zero_ne_succ (ih σ)
  | succ_inj _ ih => intro σ; exact .succ_inj (ih σ)
  | add_zero => intros; exact .add_zero
  | add_succ => intros; exact .add_succ
  | mul_zero => intros; exact .mul_zero
  | mul_succ => intros; exact .mul_succ
  | @ind Γ φ _ _ ih₁ ih₂ =>
    intro σ
    have h₁ := ih₁ σ; rw [Formula.inst_subst] at h₁
    have h₂ := ih₂ σ
    simp only [Formula.subst, Formula.succInst_subst] at h₂
    exact .ind h₁ h₂

/-- Weakening a derivation under a binder. -/
theorem Proves.lift {Γ : List Formula} {φ : Formula} (h : Γ ⊢ₕ φ) :
    Proves (Γ.map Formula.lift) (Formula.lift φ) := h.subst Tm.shift

/-- Carry a derivation under `∃`-elimination. -/
theorem Proves.under {Γ : List Formula} {φ ψ : Formula} (h : Γ ⊢ₕ φ) :
    Proves (ψ :: Γ.map Formula.lift) (Formula.lift φ) := h.lift.wk

/-! ## The pairing formula -/

/-- `z = ⟨a, b⟩`. -/
def Formula.pair (a b z : Tm) : Formula :=
  add z z ≐ add (mul (add a b) (succ (add a b))) (add b b)

@[simp, ha_simps] theorem Formula.pair_subst (a b z : Tm) (σ : Nat → Tm) :
    (Formula.pair a b z).subst σ = Formula.pair (a.subst σ) (b.subst σ) (z.subst σ) := rfl

/-- Put a proved formula into the context. -/
theorem Proves.cut {Γ : List Formula} {φ ψ : Formula} (h : Proves Γ φ) (k : Proves (φ :: Γ) ψ) :
    Proves Γ ψ := Proves.impE (Proves.impI k) h

/-- Split a conjunction in the context. -/
theorem Proves.andL {Γ : List Formula} {φ ψ χ : Formula} (h : Proves (φ :: ψ :: Γ) χ) :
    Proves ((φ ⋏ ψ) :: Γ) χ :=
  Proves.impE (Proves.impE (Proves.impI (Proves.impI h)).wk
    (Proves.andE₂ (Proves.hyp List.mem_cons_self))) (Proves.andE₁ (Proves.hyp List.mem_cons_self))

/-! ## Halving -/

/-- `∀x y. x + x = y + y ⊃ x = y` -/
theorem half_inj : [] ⊢ₕ ∀' (∀' (add (var 1) (var 1) ≐ add (var 0) (var 0) ⊃ var 1 ≐ var 0)) := by
  apply Proves.allI; apply Proves.allI; ha_simp
  apply Proves.impI
  ha_get t := (trichotomy.inst1 (var 1)).inst1 (var 0)
  refine Proves.orE t.ofNil ?_ ?_
  · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    exact Proves.absurd_succ (Proves.cancel (a := succ (add (var 0) (succ (var 0)))) (b := zero)
      (c := add (var 2) (var 2)) (by ha_ring))
  refine Proves.orE (Proves.hyp List.mem_cons_self) ?_ ?_
  · exact Proves.hyp List.mem_cons_self
  · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    exact Proves.absurd_succ (Proves.cancel (a := succ (add (var 0) (succ (var 0)))) (b := zero)
      (c := add (var 1) (var 1)) (by ha_ring))

theorem Proves.half {Γ : List Formula} {x y : Tm} (h : Proves Γ (add x x ≐ add y y)) :
    Proves Γ (x ≐ y) := by
  ha_get e := (half_inj.inst1 x).inst1 y
  exact Proves.impE e.ofNil h

/-! ## Triangular numbers -/

/-- `∀n. ∃h. h + h = n · S n ∧ ∃j. n + j = h` -/
theorem tri_ex : [] ⊢ₕ ∀' (∃' ((add (var 0) (var 0) ≐ mul (var 1) (succ (var 1))) ⋏
    ∃' (add (var 2) (var 0) ≐ var 1))) := by
  apply Proves.ind
  · ha_simp
    refine Proves.exI (t := zero) ?_
    ha_simp
    refine Proves.andI (by ha_ring) (Proves.exI (t := zero) ?_)
    ha_simp; ha_ring
  · apply Proves.allI; apply Proves.impI; ha_simp
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    apply Proves.andL
    refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    ha_simp
    -- `j, h, n` are the variables `0, 1, 2`
    refine Proves.exI (t := add (var 1) (succ (var 2))) ?_
    ha_simp
    refine Proves.andI ?_ (Proves.exI (t := add (var 0) (var 2)) ?_)
    · ha_ring
    · ha_simp; ha_ring

/-! ## Pairing -/

/-- Pairs exist: `∃z. z = ⟨a, b⟩`. -/
theorem Proves.pair_ex {Γ : List Formula} (a b : Tm) :
    Proves Γ (∃' (Formula.pair (Tm.lift a) (Tm.lift b) (var 0))) := by
  ha_get t := tri_ex.inst1 (add a b)
  refine Proves.exE t.ofNil ?_
  apply Proves.andL
  simp only [Formula.pair]; ha_simp
  refine Proves.exI (t := add (var 0) (Tm.lift b)) ?_
  ha_simp
  ha_ring

/-- Pairing is functional. -/
theorem Proves.pair_fun {Γ : List Formula} {a b z z' : Tm} (h : Proves Γ (Formula.pair a b z))
    (h' : Proves Γ (Formula.pair a b z')) : Proves Γ (z ≐ z') := by
  simp only [Formula.pair] at h h'
  exact Proves.half (by ha_ring)

/-- The components are bounded: `⟨a, b⟩ = a + b + k`. -/
theorem Proves.pair_le {Γ : List Formula} {a b z : Tm} (h : Proves Γ (Formula.pair a b z)) :
    Proves Γ (∃' (add (add (Tm.lift a) (Tm.lift b)) (var 0) ≐ Tm.lift z)) := by
  ha_get t := tri_ex.inst1 (add a b)
  refine Proves.cut h (Proves.exE t.ofNil ?_)
  apply Proves.andL
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  simp only [Formula.pair]; ha_simp
  -- `j, h` are the variables `0, 1`; first `z = h + b`
  refine Proves.cut (Proves.half (x := Tm.lift (Tm.lift z)) (y := add (var 1) (Tm.lift (Tm.lift b)))
    (by ha_ring)) ?_
  refine Proves.exI (t := add (var 0) (Tm.lift (Tm.lift b))) ?_
  ha_simp
  ha_ring

/-- If `a + b < c + d` then `⟨a, b⟩ ≠ ⟨c, d⟩`. -/
theorem Proves.pair_lt_absurd {Γ : List Formula} {a b c d z : Tm} {φ : Formula}
    (h : Proves Γ (Formula.pair a b z)) (h' : Proves Γ (Formula.pair c d z))
    (hl : Proves Γ (Formula.lt (add a b) (add c d))) : Proves Γ φ := by
  simp only [Formula.pair] at h h'
  unfold Formula.lt at hl
  refine Proves.cut h (Proves.cut h'.wk (Proves.exE hl.wk.wk ?_))
  ha_simp
  -- `k` is variable `0`; `⟨c, d⟩ - ⟨a, b⟩ = S j` for this `j`
  exact Proves.absurd_succ (Proves.cancel
    (a := succ (add (add (add a.lift a.lift)
      (mul (var 0) (succ (add (add a.lift b.lift) (add a.lift b.lift)))))
      (add (mul (succ (var 0)) (succ (var 0))) (add d.lift d.lift))))
    (b := zero)
    (c := add (mul (add a.lift b.lift) (succ (add a.lift b.lift))) (add b.lift b.lift))
    (by ha_ring))

/-- Pairing is injective. -/
theorem Proves.pair_inj {Γ : List Formula} {a b c d z : Tm}
    (h : Proves Γ (Formula.pair a b z)) (h' : Proves Γ (Formula.pair c d z)) :
    Proves Γ (a ≐ c) ∧ Proves Γ (b ≐ d) := by
  have hn : Proves Γ (add a b ≐ add c d) := by
    ha_get t := (trichotomy.inst1 (add a b)).inst1 (add c d)
    refine Proves.orE t.ofNil (Proves.pair_lt_absurd h.wk h'.wk (Proves.hyp List.mem_cons_self)) ?_
    refine Proves.orE (Proves.hyp List.mem_cons_self) (Proves.hyp List.mem_cons_self) ?_
    exact Proves.pair_lt_absurd h'.wk.wk h.wk.wk (Proves.hyp List.mem_cons_self)
  have hbd : Proves Γ (b ≐ d) := by
    simp only [Formula.pair] at h h'
    exact Proves.half (Proves.cancel (c := mul (add a b) (succ (add a b))) (by ha_ring))
  exact ⟨Proves.cancel (c := b) (by ha_ring), hbd⟩

/-- Every number is a pair: `∀z. ∃a b. z = ⟨a, b⟩`. -/
theorem pair_surj : [] ⊢ₕ ∀' (∃' (∃' (Formula.pair (var 1) (var 0) (var 2)))) := by
  apply Proves.ind
  · ha_simp
    refine Proves.exI (t := zero) ?_; ha_simp
    refine Proves.exI (t := zero) ?_; simp only [Formula.pair]; ha_simp
    ha_ring
  · apply Proves.allI; apply Proves.impI; ha_simp
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    -- `b, a, z` are the variables `0, 1, 2`
    ha_get zs := zero_or_succ.inst1 (var 1)
    refine Proves.orE zs.ofNil ?_ ?_
    · -- `⟨0, b⟩ + 1 = ⟨b + 1, 0⟩`
      refine Proves.exI (t := succ (var 0)) ?_; ha_simp
      refine Proves.exI (t := zero) ?_; simp only [Formula.pair] at *; ha_simp
      ha_ring
    · -- `⟨a' + 1, b⟩ + 1 = ⟨a', b + 1⟩`
      refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
      ha_simp
      refine Proves.exI (t := var 0) ?_; ha_simp
      refine Proves.exI (t := succ (var 1)) ?_; simp only [Formula.pair] at *; ha_simp
      ha_ring

/-- With a nonzero tag, the payload is strictly below the pair. -/
theorem Proves.pair_lt_snd {Γ : List Formula} {t p c : Tm}
    (h : Proves Γ (Formula.pair (succ t) p c)) : Proves Γ (Formula.lt p c) := by
  refine Proves.exE h.pair_le ?_
  unfold Formula.lt; ha_simp
  refine Proves.exI (t := add t.lift (var 0)) ?_
  ha_simp; ha_ring

/-- The components of the payload of a pair with nonzero tag are strictly
below the pair: if `c = ⟨t + 1, ⟨x, y⟩⟩` then `x < c` and `y < c`. -/
theorem Proves.pair_lt_inner {Γ : List Formula} {t p c x y : Tm}
    (h : Proves Γ (Formula.pair (succ t) p c)) (hp : Proves Γ (Formula.pair x y p)) :
    Proves Γ (Formula.lt x c) ∧ Proves Γ (Formula.lt y c) := by
  constructor
  all_goals
    refine Proves.exE h.pair_le (Proves.exE (hp.pair_le.under) ?_)
    unfold Formula.lt; ha_simp
    -- `k', k` are the variables `0, 1`
  · refine Proves.exI (t := add (add (add t.lift.lift (var 1)) (var 0)) y.lift.lift) ?_
    ha_simp; ha_ring
  · refine Proves.exI (t := add (add (add t.lift.lift (var 1)) (var 0)) x.lift.lift) ?_
    ha_simp; ha_ring

end HA
