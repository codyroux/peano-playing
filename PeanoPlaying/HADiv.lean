import PeanoPlaying.HAPair

/-!
# Division with remainder and the β-function in HA

`mod s m x` is `∃q. s = q·m + x ∧ x < m`. For a positive modulus, we prove
inside HA that the remainder exists and is unique. Gödel's β-function
`β(s, t, i) = s mod (1 + (i+1)·t)` is the instance used by the encodings
(`DSL.fBeta`).
-/

namespace HA

open Tm Formula

/-- `x = s mod m`. -/
def Formula.mod (s m x : Tm) : Formula :=
  ∃' ((Tm.lift s ≐ add (mul (var 0) (Tm.lift m)) (Tm.lift x)) ⋏ Formula.lt (Tm.lift x) (Tm.lift m))

@[simp, ha_simps] theorem Formula.mod_subst (s m x : Tm) (σ : Nat → Tm) :
    (Formula.mod s m x).subst σ = Formula.mod (s.subst σ) (m.subst σ) (x.subst σ) := by
  simp only [Formula.mod, Formula.subst, Tm.subst, Tm.lift_subst_up, Tm.up_zero, Formula.lt_subst]

/-- `∀n s. ∃x. x = s mod S n` -/
theorem mod_ex : [] ⊢ₕ ∀' (∀' (∃' (Formula.mod (var 1) (succ (var 2)) (var 0)))) := by
  apply Proves.allI
  apply Proves.ind
  · -- `0 = 0·m + 0`
    ha_simp
    refine Proves.exI (t := zero) ?_
    simp only [Formula.mod, Formula.lt]; ha_simp
    refine Proves.exI (t := zero) ?_; ha_simp
    refine Proves.andI (by ha_ring) (Proves.exI (t := var 0) ?_)
    ha_simp; ha_ring
  · apply Proves.allI; apply Proves.impI
    simp only [Formula.mod, Formula.lt]; ha_simp
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    apply Proves.andL
    refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_; ha_simp
    -- `k, q, x, s, n` are the variables `0, 1, 2, 3, 4`
    ha_get zs := zero_or_succ.inst1 (var 0)
    refine Proves.orE zs.ofNil ?_ ?_
    · -- `x + 1 = m`: the remainder wraps around to `0`
      refine Proves.exI (t := zero) ?_; ha_simp
      refine Proves.exI (t := succ (var 1)) ?_; ha_simp
      refine Proves.andI (by ha_ring) (Proves.exI (t := var 4) ?_)
      ha_simp; ha_ring
    · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
      -- `k', k, q, x, s, n` are the variables `0, 1, 2, 3, 4, 5`
      refine Proves.exI (t := succ (var 3)) ?_; ha_simp
      refine Proves.exI (t := var 2) ?_; ha_simp
      refine Proves.andI (by ha_ring) (Proves.exI (t := var 0) ?_)
      ha_simp; ha_ring

/-- `∀n s x x'. x = s mod S n ⊃ x' = s mod S n ⊃ x = x'` -/
theorem mod_unique : [] ⊢ₕ ∀' (∀' (∀' (∀' (Formula.mod (var 2) (succ (var 3)) (var 1) ⊃
    Formula.mod (var 2) (succ (var 3)) (var 0) ⊃ var 1 ≐ var 0)))) := by
  apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.allI
  apply Proves.impI; apply Proves.impI
  simp only [Formula.mod, Formula.lt]; ha_simp
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_; ha_simp
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_; ha_simp
  -- `k', q', k, q, x', x, s, n` are the variables `0, …, 7`
  ha_get t := (trichotomy.inst1 (var 3)).inst1 (var 1)
  refine Proves.orE t.ofNil ?_ ?_
  · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    exact Proves.absurd_succ (Proves.cancel (a := succ (add (add (mul (var 0) (succ (var 8))) (var 5))
      (var 3))) (b := zero) (c := succ (var 8)) (by ha_ring))
  refine Proves.orE (Proves.hyp List.mem_cons_self) ?_ ?_
  · exact Proves.cancel (c := mul (var 3) (succ (var 7))) (by ha_ring)
  · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    exact Proves.absurd_succ (Proves.cancel (a := succ (add (add (mul (var 0) (succ (var 8))) (var 6))
      (var 1))) (b := zero) (c := succ (var 8)) (by ha_ring))

/-! ### Rule forms -/

theorem Proves.mod_exists {Γ : List Formula} (s n : Tm) :
    Proves Γ (∃' (Formula.mod (Tm.lift s) (succ (Tm.lift n)) (var 0))) := by
  ha_get e := (HA.mod_ex.inst1 n).inst1 s
  exact e.ofNil

theorem Proves.mod_uniq {Γ : List Formula} {s n x x' : Tm}
    (h : Proves Γ (Formula.mod s (succ n) x)) (h' : Proves Γ (Formula.mod s (succ n) x')) :
    Proves Γ (x ≐ x') := by
  ha_get e := (((HA.mod_unique.inst1 n).inst1 s).inst1 x).inst1 x'
  exact Proves.impE (Proves.impE e.ofNil h) h'

theorem Proves.mod_lt {Γ : List Formula} {s m x : Tm} (h : Proves Γ (Formula.mod s m x)) :
    Proves Γ (Formula.lt x m) := by
  unfold Formula.mod at h
  refine Proves.exE h ?_
  ha_simp
  exact Proves.andE₂ (Proves.hyp List.mem_cons_self)

theorem Proves.mod_intro {Γ : List Formula} {s m x : Tm} (q : Tm)
    (h : Proves Γ (s ≐ add (mul q m) x)) (hl : Proves Γ (Formula.lt x m)) :
    Proves Γ (Formula.mod s m x) := by
  unfold Formula.mod
  refine Proves.exI (t := q) ?_
  ha_simp
  exact Proves.andI h hl

/-- Adding a multiple of a multiple of the modulus does not change the remainder. -/
theorem Proves.mod_add_mul {Γ : List Formula} {s m x M r : Tm} (z : Tm)
    (h : Proves Γ (Formula.mod s m x)) (hd : Proves Γ (M ≐ mul r m)) :
    Proves Γ (Formula.mod (add s (mul M z)) m x) := by
  unfold Formula.mod at h
  refine Proves.cut hd (Proves.exE h.wk ?_)
  ha_simp
  apply Proves.andL
  refine Proves.mod_intro (add (var 0) (mul (Tm.lift r) (Tm.lift z))) (by ha_ring)
    (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## The β-function -/

/-- `x = β(s, t, i) = s mod (1 + (i+1)·t)`. -/
def Formula.beta (s t i x : Tm) : Formula := Formula.mod s (succ (mul (succ i) t)) x

@[simp, ha_simps] theorem Formula.beta_subst (s t i x : Tm) (σ : Nat → Tm) :
    (Formula.beta s t i x).subst σ =
      Formula.beta (s.subst σ) (t.subst σ) (i.subst σ) (x.subst σ) := by
  simp only [Formula.beta, Formula.mod_subst, Tm.subst]

theorem Proves.beta_exists {Γ : List Formula} (s t i : Tm) :
    Proves Γ (∃' (Formula.beta (Tm.lift s) (Tm.lift t) (Tm.lift i) (var 0))) := by
  have := Proves.mod_exists (Γ := Γ) s (mul (succ i) t)
  ha_simp at this
  exact this

theorem Proves.beta_uniq {Γ : List Formula} {s t i x x' : Tm}
    (h : Proves Γ (Formula.beta s t i x)) (h' : Proves Γ (Formula.beta s t i x')) :
    Proves Γ (x ≐ x') := Proves.mod_uniq h h'

theorem Proves.beta_lt {Γ : List Formula} {s t i x : Tm} (h : Proves Γ (Formula.beta s t i x)) :
    Proves Γ (Formula.lt x (succ (mul (succ i) t))) := Proves.mod_lt h

/-! ## Divisibility -/

/-- `a ∣ b`, as `∃r. b = r·a`. -/
def Formula.dvd (a b : Tm) : Formula := ∃' (Tm.lift b ≐ mul (var 0) (Tm.lift a))

@[simp, ha_simps] theorem Formula.dvd_subst (a b : Tm) (σ : Nat → Tm) :
    (Formula.dvd a b).subst σ = Formula.dvd (a.subst σ) (b.subst σ) := by
  simp only [Formula.dvd, Formula.subst, Tm.subst, Tm.lift_subst_up, Tm.up_zero]

/-- Modus ponens with an instance of a universal statement. -/
theorem Proves.mp_all {Γ : List Formula} {φ A B : Formula} (h : Proves Γ (∀' φ)) (t : Tm)
    (e : φ.inst t = (A ⊃ B)) (ha : Proves Γ A) : Proves Γ B :=
  Proves.impE (e ▸ Proves.allE h) ha

/-- Some positive number is divisible by all of `1, …, N`:
`∀N. ∃f. (∃f₀. f = S f₀) ∧ ∀d < N. S d ∣ f` -/
theorem fact_ex : [] ⊢ₕ ∀' (∃' ((∃' (var 1 ≐ succ (var 0))) ⋏
    ∀' (Formula.lt (var 0) (var 2) ⊃ Formula.dvd (succ (var 0)) (var 1)))) := by
  apply Proves.ind
  · ha_simp
    refine Proves.exI (t := succ zero) ?_; ha_simp
    refine Proves.andI (Proves.exI (t := zero) (by ha_simp; exact .refl)) ?_
    apply Proves.allI; apply Proves.impI
    ha_get nz := not_lt_zero.inst1 (var 0)
    exact Proves.botE (Proves.impE nz.ofNil (Proves.hyp List.mem_cons_self))
  · apply Proves.allI; apply Proves.impI; ha_simp
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    apply Proves.andL
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    -- `f₀, f, N` are the variables `0, 1, 2`
    refine Proves.exI (t := mul (var 1) (succ (var 2))) ?_; ha_simp
    refine Proves.andI ?_ ?_
    · refine Proves.exI (t := add (add (mul (var 0) (var 2)) (var 0)) (var 2)) ?_
      ha_simp; ha_ring
    apply Proves.allI; apply Proves.impI; ha_simp
    -- `d, f₀, f, N` are the variables `0, 1, 2, 3`
    ha_get inv := (lt_succ_inv.inst1 (var 0)).inst1 (var 3)
    refine Proves.orE (Proves.impE inv.ofNil (Proves.hyp List.mem_cons_self)) ?_ ?_
    · refine Proves.exE (Proves.mp_all (Proves.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (var 0)
        (by ha_simp; unfold Formula.dvd; rfl)
        (Proves.hyp List.mem_cons_self)) ?_
      unfold Formula.dvd; ha_simp
      refine Proves.exI (t := mul (var 0) (succ (var 4))) ?_
      ha_simp; ha_ring
    · unfold Formula.dvd
      refine Proves.exI (t := var 2) ?_
      ha_simp; ha_ring

/-! ## Coprimality, in Bézout form -/

/-- `a` is invertible modulo `b`: `∃x y. x·a = y·b + 1`. -/
def Formula.cop (a b : Tm) : Formula :=
  ∃' (∃' (mul (var 1) (Tm.lift (Tm.lift a)) ≐ add (mul (var 0) (Tm.lift (Tm.lift b))) (succ zero)))

@[simp, ha_simps] theorem Formula.cop_subst (a b : Tm) (σ : Nat → Tm) :
    (Formula.cop a b).subst σ = Formula.cop (a.subst σ) (b.subst σ) := by
  simp only [Formula.cop, Formula.subst, Tm.subst, Tm.lift_subst_up, Tm.up_zero, Tm.up_succ,
    Tm.lift_eq, Tm.lift_var]

theorem Proves.cop_intro {Γ : List Formula} {a b : Tm} (x y : Tm)
    (h : Proves Γ (mul x a ≐ add (mul y b) (succ zero))) : Proves Γ (Formula.cop a b) := by
  unfold Formula.cop
  refine Proves.exI (t := x) ?_; ha_simp
  refine Proves.exI (t := y) ?_; ha_simp
  exact h

/-- Invertible elements are closed under products. -/
theorem Proves.cop_mul {Γ : List Formula} {a a' b : Tm} (h : Proves Γ (Formula.cop a b))
    (h' : Proves Γ (Formula.cop a' b)) : Proves Γ (Formula.cop (mul a a') b) := by
  unfold Formula.cop at h h'
  refine Proves.cut h' (Proves.exE h.wk ?_); ha_simp
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  ha_simp
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
  -- `y', x', y, x` are the variables `0, 1, 2, 3`
  refine Proves.cop_intro (mul (var 3) (var 1))
    (add (add (mul (mul (var 2) (var 0)) b.lift.lift.lift.lift) (var 2)) (var 0)) ?_
  ha_ring

/-- The β-moduli are pairwise coprime: if `l = k + S d`, `S d ∣ t` and `t > 0`,
then `1 + (k+1)·t` is invertible modulo `1 + (l+1)·t`. -/
theorem Proves.cop_moduli {Γ : List Formula} {k l d r t τ : Tm}
    (hl : Proves Γ (l ≐ add k (succ d))) (hd : Proves Γ (t ≐ mul r (succ d)))
    (ht : Proves Γ (t ≐ succ τ)) :
    Proves Γ (Formula.cop (succ (mul (succ k) t)) (succ (mul (succ l) t))) := by
  refine Proves.cop_intro (mul (mul (mul (mul (succ l) (succ l)) (succ l)) r) t)
    (add (mul (mul (add (mul (mul (succ k) (succ l)) r) (succ zero)) (succ l)) τ)
      (add (mul (mul (succ k) (mul (succ l) (succ l))) r) l)) ?_
  ha_ring

end HA
