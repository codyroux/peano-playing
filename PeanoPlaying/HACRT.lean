import PeanoPlaying.HADiv

/-!
# Extending β-codes in HA (Chinese remainder theorem)

`ext1`: for every β-pair `(s, t)`, length `n` and value `v`, there is a
β-pair `(s', t')` that agrees with `(s, t)` below `n` and has `v` at `n`.
-/

namespace HA

open Tm Formula

/-! ## Helpers -/

/-- The `n`-th hypothesis. -/
theorem Proves.ix {Γ : List Formula} (n : Nat) (h : n < Γ.length := by simp) : Proves Γ (Γ[n]) :=
  Proves.hyp (List.getElem_mem h)

/-- `#h n`: the `n`-th hypothesis, by a membership proof built syntactically. -/
macro "#h " n:num : term => do
  let mut t ← `(List.mem_cons_self)
  for _ in [0:n.getNat] do
    t ← `(List.mem_cons_of_mem _ $t)
  `(Proves.hyp $t)

/-- Instantiate two universal quantifiers. -/
theorem Proves.inst2 {Γ : List Formula} {φ : Formula} (h : Proves Γ (∀' (∀' φ))) (a b : Tm) :
    Proves Γ ((φ.subst (Tm.up (Tm.inst a))).inst b) := Proves.allE (Proves.allE h)

/-- Split a conjunction in the second position of the context. -/
theorem Proves.andL₂ {Γ : List Formula} {φ ψ χ θ : Formula} (h : Proves (φ :: ψ :: χ :: Γ) θ) :
    Proves (φ :: (ψ ⋏ χ) :: Γ) θ := by
  have h' : Proves Γ (χ ⊃ ψ ⊃ φ ⊃ θ) := Proves.impI (Proves.impI (Proves.impI h))
  exact Proves.impE (Proves.impE (Proves.impE h'.wk.wk
    (Proves.andE₂ (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
    (Proves.andE₁ (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
    (Proves.hyp List.mem_cons_self)

theorem Proves.lt_ne {Γ : List Formula} {a b : Tm} {φ : Formula} (h : Proves Γ (Formula.lt a b))
    (e : Proves Γ (a ≐ b)) : Proves Γ φ := by
  unfold Formula.lt at h
  refine Proves.cut e (Proves.exE h.wk ?_)
  ha_simp
  exact Proves.absurd_succ (Proves.cancel (a := succ (var 0)) (b := zero) (c := Tm.lift a) (by ha_ring))

theorem Proves.lt_zero {Γ : List Formula} {a : Tm} {φ : Formula} (h : Proves Γ (Formula.lt a zero)) :
    Proves Γ φ := by
  unfold Formula.lt at h
  refine Proves.exE h ?_
  ha_simp
  exact Proves.absurd_succ (Proves.symm (Proves.trans (Proves.symm (Proves.hyp List.mem_cons_self))
    Proves.add_succ))

theorem Proves.lt_succ_succ {Γ : List Formula} {a b : Tm} (h : Proves Γ (Formula.lt (succ a) (succ b))) :
    Proves Γ (Formula.lt a b) := by
  unfold Formula.lt at h ⊢
  refine Proves.exE h ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  exact Proves.succ_inj (by ha_ring)

theorem Proves.lt_succ_right {Γ : List Formula} {a b : Tm} (h : Proves Γ (Formula.lt a b)) :
    Proves Γ (Formula.lt a (succ b)) := by
  unfold Formula.lt at h ⊢
  refine Proves.exE h ?_; ha_simp
  refine Proves.exI (t := succ (var 0)) ?_; ha_simp
  ha_ring

theorem Proves.lt_of_succ {Γ : List Formula} {a b : Tm} (h : Proves Γ (Formula.lt (succ a) b)) :
    Proves Γ (Formula.lt a b) := by
  unfold Formula.lt at h ⊢
  refine Proves.exE h ?_; ha_simp
  refine Proves.exI (t := succ (var 0)) ?_; ha_simp
  ha_ring

theorem Proves.lt_self_succ {Γ : List Formula} (a : Tm) : Proves Γ (Formula.lt a (succ a)) := by
  unfold Formula.lt
  refine Proves.exI (t := zero) ?_; ha_simp
  ha_ring

/-- Case analysis on `a < S b`. -/
theorem Proves.lt_split {Γ : List Formula} {a b : Tm} {φ : Formula}
    (h : Proves Γ (Formula.lt a (succ b))) (k₁ : Proves (Formula.lt a b :: Γ) φ)
    (k₂ : Proves ((a ≐ b) :: Γ) φ) : Proves Γ φ := by
  ha_get inv := (lt_succ_inv.inst1 a).inst1 b
  exact Proves.orE (Proves.impE inv.ofNil h) k₁ k₂

/-! ## Congruence -/

theorem Proves.lt_congr {Γ : List Formula} {a b a' b' : Tm} (h : Proves Γ (Formula.lt a b))
    (ha : Proves Γ (a ≐ a')) (hb : Proves Γ (b ≐ b')) : Proves Γ (Formula.lt a' b') := by
  unfold Formula.lt at h ⊢
  refine Proves.cut ha (Proves.cut hb.wk (Proves.exE h.wk.wk ?_))
  ha_simp
  refine Proves.exI (t := var 0) ?_
  ha_simp; ha_ring

theorem Proves.mod_congr {Γ : List Formula} {s m x s' m' x' : Tm} (h : Proves Γ (Formula.mod s m x))
    (hs : Proves Γ (s ≐ s')) (hm : Proves Γ (m ≐ m')) (hx : Proves Γ (x ≐ x')) :
    Proves Γ (Formula.mod s' m' x') := by
  unfold Formula.mod at h
  refine Proves.cut hs (Proves.cut hm.wk (Proves.cut hx.wk.wk (Proves.exE h.wk.wk.wk ?_)))
  ha_simp
  apply Proves.andL
  refine Proves.mod_intro (var 0) (by ha_ring)
    (Proves.lt_congr (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (by ha_ring) (by ha_ring))

theorem Proves.beta_congr {Γ : List Formula} {s t i x s' t' i' x' : Tm}
    (h : Proves Γ (Formula.beta s t i x)) (hs : Proves Γ (s ≐ s')) (ht : Proves Γ (t ≐ t'))
    (hi : Proves Γ (i ≐ i')) (hx : Proves Γ (x ≐ x')) : Proves Γ (Formula.beta s' t' i' x') := by
  unfold Formula.beta at h ⊢
  exact Proves.mod_congr h hs (by ha_ring) hx

/-! ## Targets -/

/-- The sequence to be coded: `β(s, t, j)` for `j < n`, then `v` at `n`. -/
def Formula.tgt (s t n v j y : Tm) : Formula :=
  (Formula.lt j n ⋏ Formula.beta s t j y) ⋎ ((j ≐ n) ⋏ (y ≐ v))

@[simp, ha_simps] theorem Formula.tgt_subst (s t n v j y : Tm) (σ : Nat → Tm) :
    (Formula.tgt s t n v j y).subst σ =
      Formula.tgt (s.subst σ) (t.subst σ) (n.subst σ) (v.subst σ) (j.subst σ) (y.subst σ) := by
  simp only [Formula.tgt, Formula.subst, Formula.lt_subst, Formula.beta_subst]

theorem Proves.tgt_congr {Γ : List Formula} {s t n v j y j' : Tm}
    (h : Proves Γ (Formula.tgt s t n v j y)) (hj : Proves Γ (j ≐ j')) :
    Proves Γ (Formula.tgt s t n v j' y) := by
  unfold Formula.tgt at h ⊢
  refine Proves.cut hj (Proves.orE h.wk ?_ ?_)
  · apply Proves.andL
    refine .orI₁ (.andI (Proves.lt_congr (Proves.hyp List.mem_cons_self) (by ha_ring) (by ha_ring)) ?_)
    exact Proves.beta_congr (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (by ha_ring) (by ha_ring) (by ha_ring) (by ha_ring)
  · apply Proves.andL
    exact .orI₂ (.andI (by ha_ring) (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Every target lies below its new modulus `1 + (j+1)·t'`, when
`t' = f·(1 + n·t + v)` with `f > 0`. -/
theorem Proves.tgt_below {Γ : List Formula} {s t n v j y t' f f₀ : Tm}
    (h : Proves Γ (Formula.tgt s t n v j y))
    (ht : Proves Γ (t' ≐ mul f (succ (add (mul n t) v)))) (hf : Proves Γ (f ≐ succ f₀)) :
    Proves Γ (Formula.lt y (succ (mul (succ j) t'))) := by
  unfold Formula.tgt at h
  refine Proves.cut ht (Proves.cut hf.wk (Proves.orE h.wk.wk ?_ ?_))
  · apply Proves.andL
    -- `y + S k₁ = S (S j · t)` and `j + S k₂ = n`
    refine Proves.cut (Proves.beta_lt (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
    ha_simp
    unfold Formula.lt; ha_simp
    -- `k₂, k₁` are the variables `0, 1`
    refine Proves.exI (t := add (add (mul (succ j.lift.lift) (add (add (mul (add j.lift.lift (var 0))
      t.lift.lift) v.lift.lift) (mul f₀.lift.lift (succ (add (mul n.lift.lift t.lift.lift) v.lift.lift)))))
      (succ j.lift.lift)) (var 1)) ?_
    ha_simp; ha_ring
  · apply Proves.andL
    unfold Formula.lt
    refine Proves.exI (t := add (add (add (mul n t) (succ zero))
      (mul f₀ (succ (add (mul n t) v)))) (mul j t')) ?_
    ha_simp; ha_ring

/-! ## The extension lemma -/

/-- The CRT invariant at stage `k` (variable `0`), for parameters
`t', f₀, f, v, n, t, s` (variables `1, …, 7`): for some `s', M`,
1. the targets below `k` are coded by `(s', t')`;
2. the moduli `1 + (j+1)·t'` below `k` divide `M`;
3. `M` is invertible modulo the later moduli up to `n`. -/
def crtInv : Formula :=
  Formula.lt (var 0) (succ (succ (var 5))) ⊃ ∃' (∃' (
    (∀' (Formula.lt (var 0) (var 3) ⊃ ∃' (Formula.tgt (var 11) (var 10) (var 9) (var 8) (var 1) (var 0) ⋏
      Formula.beta (var 3) (var 5) (var 1) (var 0)))) ⋏
    (∀' (Formula.lt (var 0) (var 3) ⊃ Formula.dvd (succ (mul (succ (var 0)) (var 4))) (var 1))) ⋏
    (∀' (∀' ((var 1 ≐ add (var 4) (var 0)) ⊃ Formula.lt (var 1) (succ (var 9)) ⊃
      Formula.cop (var 2) (succ (mul (succ (var 1)) (var 5))))))))

/-- **β-extension**: `∀s t n v. ∃s' t'. (∀j < n. ∀y. β(s,t,j) = y ⊃ β(s',t',j) = y) ∧ β(s',t',n) = v` -/
theorem ext1 : [] ⊢ₕ ∀' (∀' (∀' (∀' (∃' (∃' (
    (∀' (Formula.lt (var 0) (var 4) ⊃ ∀' (Formula.beta (var 7) (var 6) (var 1) (var 0) ⊃
      Formula.beta (var 3) (var 2) (var 1) (var 0)))) ⋏
    Formula.beta (var 1) (var 0) (var 3) (var 2))))))) := by
  apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.allI; ha_simp
  -- `v, n, t, s` are the variables `0, 1, 2, 3`; get `f`, divisible by `1, …, n`
  ha_get fe := fact_ex.inst1 (var 1)
  refine Proves.exE fe.ofNil ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (Proves.ix 0) ?_; ha_simp
  -- `f₀, f, v, n, t, s` are `0, …, 5`; let `t' = f·(1 + n·t + v)`
  refine Proves.exE (φ := var 0 ≐ Tm.lift (mul (var 1) (succ (add (mul (var 3) (var 4)) (var 2)))))
    (Proves.exI (t := mul (var 1) (succ (add (mul (var 3) (var 4)) (var 2)))) (by ha_simp; exact .refl)) ?_
  ha_simp
  -- `t', f₀, f, v, n, t, s` are `0, …, 6`
  refine Proves.cut (φ := ∀' crtInv) ?_ ?_
  · apply Proves.ind
    · -- `s' = 0`, `M = 1`
      unfold crtInv; ha_simp
      apply Proves.impI
      refine Proves.exI (t := zero) ?_; ha_simp
      refine Proves.exI (t := succ zero) ?_; ha_simp
      refine Proves.andI ?_ (Proves.andI ?_ ?_)
      · apply Proves.allI; apply Proves.impI; exact Proves.lt_zero (Proves.ix 0)
      · apply Proves.allI; apply Proves.impI; exact Proves.lt_zero (Proves.ix 0)
      · apply Proves.allI; apply Proves.allI; apply Proves.impI; apply Proves.impI; ha_simp
        exact Proves.cop_intro (succ zero) zero (by ha_ring)
    apply Proves.allI; apply Proves.impI
    unfold crtInv; ha_simp
    apply Proves.impI
    -- `k, t', f₀, f, v, n, t, s` are `0, …, 7`
    refine Proves.exE (Proves.impE (Proves.ix 1) (Proves.lt_of_succ (Proves.ix 0))) ?_; ha_simp
    refine Proves.exE (Proves.ix 0) ?_; ha_simp
    apply Proves.andL; apply Proves.andL₂
    -- `M, s', k, t', f₀, f, v, n, t, s` are `0, …, 9`
    refine Proves.cut (Proves.lt_succ_succ (Proves.ix 4)) ?_
    refine Proves.cut (Proves.inst2 (Proves.ix 3) (var 2) zero) ?_; ha_simp
    refine Proves.cut (Proves.impE (Proves.impE (Proves.ix 0) (by ha_ring)) (Proves.ix 1)) ?_
    -- `x·M = Y·m_k + 1`
    refine Proves.exE (Proves.ix 0) ?_; ha_simp
    refine Proves.exE (Proves.ix 0) ?_; ha_simp
    -- `Y, x, M, s', k, t', f₀, f, v, n, t, s` are `0, …, 11`; a target `y₀` at `k`
    refine Proves.cut (φ := ∃' (Formula.tgt (var 12) (var 11) (var 10) (var 9) (var 5) (var 0))) ?_ ?_
    · refine Proves.lt_split (Proves.ix 4) ?_ ?_
      · refine Proves.exE (Proves.beta_exists (var 11) (var 10) (var 4)) ?_; ha_simp
        refine Proves.exI (t := var 0) ?_; ha_simp
        exact .orI₁ (.andI (Proves.ix 1) (Proves.ix 0))
      · refine Proves.exI (t := var 8) ?_; ha_simp
        exact .orI₂ (.andI (Proves.ix 0) .refl)
    refine Proves.exE (Proves.ix 0) ?_; ha_simp
    -- `y₀, Y, x, M, s', k, t', f₀, f, v, n, t, s` are `0, …, 12`
    refine Proves.cut (Proves.tgt_below (Proves.ix 0) (Proves.ix 13) (Proves.ix 14)) ?_
    -- `s'' = s' + M·x·(y₀ + (k+1)·t'·s')` and `M'' = M·m_k`
    refine Proves.exI (t := add (var 4) (mul (var 3) (mul (var 2) (add (var 0)
      (mul (mul (succ (var 5)) (var 6)) (var 4)))))) ?_; ha_simp
    refine Proves.exI (t := mul (var 3) (succ (mul (succ (var 5)) (var 6)))) ?_; ha_simp
    refine Proves.andI ?_ (Proves.andI ?_ ?_)
    · apply Proves.allI; apply Proves.impI; ha_simp
      -- `j` is `0`
      refine Proves.lt_split (Proves.ix 0) ?_ ?_
      · refine Proves.cut (Proves.mp_all (Proves.ix 11) (var 0) (by ha_simp <;> rfl) (Proves.ix 0)) ?_
        refine Proves.exE (Proves.mp_all (Proves.ix 11) (var 0) (by ha_simp <;> rfl) (Proves.ix 1)) ?_
        ha_simp
        apply Proves.andL
        refine Proves.exE (Proves.ix 2) ?_; ha_simp
        refine Proves.exI (t := var 1) ?_; ha_simp
        exact Proves.andI (Proves.ix 1) (Proves.mod_add_mul _ (Proves.ix 2) (Proves.ix 0))
      · refine Proves.exI (t := var 1) ?_; ha_simp
        refine Proves.andI (Proves.tgt_congr (Proves.ix 3) (Proves.symm (Proves.ix 0))) ?_
        exact Proves.mod_intro (add (var 5) (mul (var 2) (add (var 1)
          (mul (mul (succ (var 6)) (var 7)) (var 5))))) (by ha_ring)
          (Proves.lt_congr (Proves.ix 2) .refl (by ha_ring))
    · apply Proves.allI; apply Proves.impI; ha_simp
      refine Proves.lt_split (Proves.ix 0) ?_ ?_
      · refine Proves.exE (Proves.mp_all (Proves.ix 11) (var 0) (by ha_simp <;> rfl) (Proves.ix 0)) ?_
        unfold Formula.dvd; ha_simp
        refine Proves.exI (t := mul (var 0) (succ (mul (succ (var 7)) (var 8)))) ?_
        ha_simp; ha_ring
      · unfold Formula.dvd
        refine Proves.exI (t := var 4) ?_
        ha_simp; ha_ring
    · apply Proves.allI; apply Proves.allI; apply Proves.impI; apply Proves.impI; ha_simp
      -- `e, l, y₀, Y, x, M, s', k, t', f₀, f, v, n, t, s` are `0, …, 14`; first `e < n`
      refine Proves.cut (φ := Formula.lt (var 0) (var 12)) ?_ ?_
      · refine Proves.exE (Proves.ix 0) ?_
        unfold Formula.lt; ha_simp
        refine Proves.exI (t := add (var 8) (var 0)) ?_
        ha_simp; ha_ring
      refine Proves.exE (Proves.mp_all (Proves.ix 20) (var 0) (by ha_simp <;> rfl) (Proves.ix 0)) ?_
      ha_simp
      -- `r, e, l, y₀, Y, x, M, s', k, t', f₀, f, v, n, t, s` are `0, …, 15`
      refine Proves.cop_mul ?_ ?_
      · refine Proves.cut (Proves.inst2 (Proves.ix 14) (var 2) (succ (var 1))) ?_; ha_simp
        exact Proves.impE (Proves.impE (Proves.ix 0) (by ha_ring)) (Proves.ix 3)
      · exact Proves.cop_moduli (d := var 1) (r := mul (var 0) (succ (add (mul (var 13) (var 14)) (var 12))))
          (τ := add (mul (var 10) (succ (add (mul (var 13) (var 14)) (var 12)))) (add (mul (var 13) (var 14)) (var 12)))
          (by ha_ring) (by ha_ring) (by ha_ring)
  · -- the invariant at `n + 1`
    refine Proves.cut ((Proves.ix 0 (by simp)).inst1 (succ (var 4))) ?_
    unfold crtInv; ha_simp
    refine Proves.exE (Proves.impE (Proves.ix 0) (Proves.lt_self_succ _)) ?_; ha_simp
    refine Proves.exE (Proves.ix 0) ?_; ha_simp
    apply Proves.andL; apply Proves.andL₂
    -- `M, s', t', f₀, f, v, n, t, s` are `0, …, 8`
    refine Proves.exI (t := var 1) ?_; ha_simp
    refine Proves.exI (t := var 2) ?_; ha_simp
    refine Proves.andI ?_ ?_
    · apply Proves.allI; apply Proves.impI; apply Proves.allI; apply Proves.impI; ha_simp
      -- `y, j` are `0, 1`
      refine Proves.exE (Proves.mp_all (Proves.ix 2) (var 1) (by ha_simp <;> rfl)
        (Proves.lt_succ_right (Proves.ix 1))) ?_
      ha_simp
      apply Proves.andL
      unfold Formula.tgt
      refine Proves.orE (Proves.ix 0) ?_ ?_
      · apply Proves.andL
        exact Proves.beta_congr (Proves.ix 3) .refl .refl .refl
          (Proves.beta_uniq (Proves.ix 1) (Proves.ix 4))
      · apply Proves.andL
        exact Proves.lt_ne (Proves.ix 5) (Proves.ix 0)
    · refine Proves.exE (Proves.mp_all (Proves.ix 0) (var 6) (by ha_simp <;> rfl)
        (Proves.lt_self_succ (var 6))) ?_
      ha_simp
      apply Proves.andL
      unfold Formula.tgt
      refine Proves.orE (Proves.ix 0) ?_ ?_
      · apply Proves.andL
        exact Proves.lt_ne (Proves.ix 0) .refl
      · apply Proves.andL
        exact Proves.beta_congr (Proves.ix 3) .refl .refl .refl (Proves.ix 1)

end HA
