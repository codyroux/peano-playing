import PeanoPlaying.HAKit

/-!
# Order in HA

`a < b` is `∃k. a + S k = b`. We prove, inside HA: case analysis on zero and
successor, irreflexivity, `¬ x < 0`, the successor characterization of `<`,
transitivity, trichotomy, and decidability of equality.
-/

namespace HA

open Tm Formula

/-! ## Helpers -/

/-- A hypothesis from a concrete context. -/
macro "ha_hyp" : tactic => `(tactic| exact Proves.hyp (by simp))

/-- Instantiate a closed `∀`-lemma and compute the result. -/
macro "ha_get " h:ident " := " e:term : tactic =>
  `(tactic| (have $h:ident := $e; ha_simp at $h:ident))

theorem Proves.absurd_succ {Γ : List Formula} {t : Tm} {φ : Formula}
    (h : Proves Γ (succ t ≐ zero)) : Proves Γ φ := .botE (.zero_ne_succ h.symm)

theorem Proves.cancel {Γ : List Formula} {a b c : Tm} (h : Proves Γ (add a c ≐ add b c)) :
    Proves Γ (a ≐ b) := by
  ha_get e := ((add_right_cancel.inst1 a).inst1 b).inst1 c
  exact Proves.impE e.ofNil h

/-- Prove an equation by semiring reasoning from equations in the context. -/
theorem Proves.ring_of {Γ : List Formula} {a b : Tm}
    (h : TmQ.mk Γ a = TmQ.mk Γ b) : Proves Γ (a ≐ b) := TmQ.eq_iff.mp h

/-! ## Zero and successor -/

/-- `∀x. x = 0 ∨ ∃y. x = S y` -/
theorem zero_or_succ : [] ⊢ₕ ∀' ((var 0 ≐ zero) ⋎ ∃' (var 1 ≐ succ (var 0))) := by
  apply Proves.ind
  · ha_simp; exact .orI₁ .refl
  · apply Proves.allI; apply Proves.impI; ha_simp
    exact .orI₂ (.exI (t := var 0) (by ha_simp; exact .refl))

/-! ## Basic facts about `<` -/

/-- `∀x. ¬ x < 0` -/
theorem not_lt_zero : [] ⊢ₕ ∀' (¬' (Formula.lt (var 0) zero)) := by
  apply Proves.allI; ha_simp
  apply Proves.impI
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
  ha_simp
  exact Proves.absurd_succ (Proves.trans (Proves.symm Proves.add_succ) (Proves.hyp List.mem_cons_self))

/-- `∀x. ¬ x < x` -/
theorem lt_irrefl : [] ⊢ₕ ∀' (¬' (Formula.lt (var 0) (var 0))) := by
  apply Proves.allI; ha_simp
  apply Proves.impI
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
  ha_simp
  exact Proves.absurd_succ (Proves.cancel (a := succ (var 0)) (b := zero) (c := var 1) (by ha_ring))

/-- `∀x y. x < S y ⊃ x < y ∨ x = y` -/
theorem lt_succ_inv :
    [] ⊢ₕ ∀' (∀' (Formula.lt (var 1) (succ (var 0)) ⊃ (Formula.lt (var 1) (var 0) ⋎ (var 1 ≐ var 0)))) := by
  apply Proves.allI; apply Proves.allI; ha_simp
  apply Proves.impI
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
  ha_simp
  -- `x + S k = S y`, with `x, y, k` the variables `2, 1, 0`
  ha_get zs := zero_or_succ.inst1 (var 0)
  refine Proves.orE zs.ofNil ?_ ?_
  · -- `k = 0`
    apply Proves.orI₂
    exact Proves.succ_inj (by ha_ring)
  · -- `k = S j`
    apply Proves.orI₁
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    refine Proves.exI (t := var 0) ?_
    ha_simp
    exact Proves.succ_inj (by ha_ring)

/-- `∀x y. x < y ⊃ x < S y` -/
theorem lt_succ_of_lt : [] ⊢ₕ ∀' (∀' (Formula.lt (var 1) (var 0) ⊃ Formula.lt (var 1) (succ (var 0)))) := by
  apply Proves.allI; apply Proves.allI; ha_simp
  apply Proves.impI
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
  ha_simp
  refine Proves.exI (t := succ (var 0)) ?_
  ha_simp
  ha_ring

/-- `∀x. x < S x` -/
theorem lt_succ_self : [] ⊢ₕ ∀' (Formula.lt (var 0) (succ (var 0))) := by
  apply Proves.allI; ha_simp
  refine Proves.exI (t := zero) ?_
  ha_simp
  ha_ring

/-- `∀x y z. x < y ⊃ y < z ⊃ x < z` -/
theorem lt_trans : [] ⊢ₕ ∀' (∀' (∀' (Formula.lt (var 2) (var 1) ⊃ Formula.lt (var 1) (var 0) ⊃
    Formula.lt (var 2) (var 0)))) := by
  apply Proves.allI; apply Proves.allI; apply Proves.allI; ha_simp
  apply Proves.impI; apply Proves.impI
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  ha_simp
  refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  ha_simp
  refine Proves.exI (t := succ (add (var 0) (var 1))) ?_
  ha_simp
  ha_ring

/-- `∀x y. x < y ∨ x = y ∨ y < x` -/
theorem trichotomy : [] ⊢ₕ ∀' (∀' (Formula.lt (var 1) (var 0) ⋎ (var 1 ≐ var 0) ⋎
    Formula.lt (var 0) (var 1))) := by
  apply Proves.allI
  apply Proves.ind
  · -- `y = 0`
    ha_simp
    ha_get zs := zero_or_succ.inst1 (var 0)
    refine Proves.orE zs.ofNil ?_ ?_
    · exact .orI₂ (.orI₁ (Proves.hyp List.mem_cons_self))
    · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
      ha_simp
      refine .orI₂ (.orI₂ (Proves.exI (t := var 0) ?_))
      ha_simp
      ha_ring
  · apply Proves.allI; apply Proves.impI; ha_simp
    refine Proves.orE (Proves.hyp List.mem_cons_self) ?_ ?_
    · -- `x < y`
      ha_get h := (lt_succ_of_lt.inst1 (var 1)).inst1 (var 0)
      exact .orI₁ (Proves.impE h.ofNil (Proves.hyp List.mem_cons_self))
    refine Proves.orE (Proves.hyp List.mem_cons_self) ?_ ?_
    · -- `x = y`
      refine .orI₁ (Proves.exI (t := zero) ?_)
      ha_simp
      ha_ring
    · -- `y < x`, i.e. `y + S k = x`
      refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
      ha_simp
      ha_get zs := zero_or_succ.inst1 (var 0)
      refine Proves.orE zs.ofNil ?_ ?_
      · exact .orI₂ (.orI₁ (by ha_ring))
      · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_
        ha_simp
        refine .orI₂ (.orI₂ (Proves.exI (t := var 0) ?_))
        ha_simp
        ha_ring

/-- `∀x y. x = y ∨ ¬ x = y` -/
theorem eq_dec : [] ⊢ₕ ∀' (∀' ((var 1 ≐ var 0) ⋎ ¬' (var 1 ≐ var 0))) := by
  apply Proves.allI; apply Proves.allI; ha_simp
  ha_get t := (trichotomy.inst1 (var 1)).inst1 (var 0)
  refine Proves.orE t.ofNil ?_ ?_
  · refine .orI₂ (Proves.impI ?_)
    refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    ha_simp
    exact Proves.absurd_succ (Proves.cancel (a := succ (var 0)) (b := zero) (c := var 1) (by ha_ring))
  refine Proves.orE (Proves.hyp List.mem_cons_self) ?_ ?_
  · exact .orI₁ (Proves.hyp List.mem_cons_self)
  · refine .orI₂ (Proves.impI ?_)
    refine Proves.exE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    ha_simp
    exact Proves.absurd_succ (Proves.cancel (a := succ (var 0)) (b := zero) (c := var 2) (by ha_ring))

end HA

namespace HA

open Tm Formula

/-! ## Substitutions on arbitrary formulas -/

theorem Formula.subst_congr (φ : Formula) {σ τ : Nat → Tm} (h : ∀ k, σ k = τ k) :
    φ.subst σ = φ.subst τ := by
  rw [show σ = τ from funext h]

@[simp] theorem Tm.comp_apply (σ τ : Nat → Tm) (k : Nat) : Tm.comp σ τ k = (σ k).subst τ := rfl

theorem Proves.cast {Γ : List Formula} {φ ψ : Formula} (h : Proves Γ φ) (e : φ = ψ) :
    Proves Γ ψ := e ▸ h

/-! ## Course-of-values induction -/

/-- `ψ(n) := ∀y < n. φ(y)` -/
def Formula.prior (φ : Formula) : Formula :=
  ∀' (Formula.lt (var 0) (var 1) ⊃ φ.subst (Tm.up Tm.shift))

/-- Normalize nested substitutions in a generic formula, and compare the
resulting substitutions pointwise. -/
macro "subst_eq" : tactic => `(tactic| (
  try simp only [Formula.inst, Formula.lift, Formula.succInst, Formula.subst, Formula.subst_comp,
    Formula.lt_subst, Formula.neg, Formula.prior, Tm.subst, Tm.inst_apply, Tm.scons_zero',
    Tm.scons_succ', Tm.shift_apply, Tm.up_zero, Tm.up_succ, Tm.lift_var, Tm.lift_zero,
    Tm.lift_succ, Tm.lift_eq]
  repeat' (first
    | rfl
    | (apply Formula.subst_congr; intro k; rcases k with _ | _ | _ | k <;>
        simp [Tm.comp, Tm.subst, Tm.up, Tm.scons, Tm.shift, Tm.inst, Tm.lift]; done)
    | congr 1)))

/-- **Course-of-values induction**, as an implication, for any formula `φ`
with variable `0` the induction variable. -/
theorem Proves.strongInd_imp {Γ : List Formula} (φ : Formula) :
    Proves Γ ((∀' (φ.prior ⊃ φ)) ⊃ ∀' φ) := by
  apply Proves.impI
  -- first `∀n. ψ(n)`, then `φ(x)` from `ψ(S x)`
  suffices hψ : Proves ((∀' (φ.prior ⊃ φ)) :: Γ) (∀' φ.prior) by
    refine Proves.impE (Proves.impI ?_) hψ
    apply Proves.allI
    ha_get ls := lt_succ_self.inst1 (var 0)
    refine Proves.impE (Proves.cast (ψ := Formula.lt (var 0) (succ (var 0)) ⊃ φ.subst Tm.var)
      (Proves.allE (t := var 0) (Proves.allE (t := succ (var 0))
        (Proves.hyp (φ := Formula.lift (∀' φ.prior)) (by simp)))) (by subst_eq)) ls.ofNil |>.cast ?_
    rw [Formula.subst_var]
  apply Proves.ind
  · -- `ψ(0)`
    refine Proves.cast (φ := ∀' (Formula.lt (var 0) zero ⊃ φ.subst Tm.var)) ?_ (by subst_eq)
    apply Proves.allI
    apply Proves.impI
    ha_get nz := not_lt_zero.inst1 (var 0)
    exact Proves.botE (Proves.impE nz.ofNil (Proves.hyp List.mem_cons_self))
  · -- `ψ(n) ⊃ ψ(S n)`
    apply Proves.allI
    apply Proves.impI
    refine Proves.cast (φ := ∀' (Formula.lt (var 0) (succ (var 1)) ⊃ φ.subst (Tm.up Tm.shift))) ?_
      (by subst_eq)
    apply Proves.allI
    apply Proves.impI
    -- `y, n` are the variables `0, 1`
    ha_get inv := (lt_succ_inv.inst1 (var 0)).inst1 (var 1)
    refine Proves.orE (Proves.impE inv.ofNil (Proves.hyp List.mem_cons_self)) ?_ ?_
    · -- `y < n`: use `ψ(n)`
      exact Proves.impE (Proves.cast (Proves.allE (t := var 0)
        (Proves.hyp (φ := Formula.lift φ.prior) (by simp))) (by subst_eq)) (Proves.hyp List.mem_cons_self)
    · -- `y = n`: the hypothesis at `n` gives `φ(n)`, then rewrite
      refine Proves.cast (Proves.eqSubst (φ := φ.subst (Tm.scons (var 0) (fun k => var (k + 3))))
        (Proves.symm (Proves.hyp List.mem_cons_self)) ?_) (by subst_eq)
      refine Proves.cast (Proves.impE (Proves.cast (ψ := Formula.lift φ.prior ⊃
          φ.subst (Tm.scons (var 1) (fun k => var (k + 2))))
        (Proves.allE (t := var 1) (Proves.hyp (φ := Formula.lift (Formula.lift (∀' (φ.prior ⊃ φ))))
          (by simp))) (by subst_eq))
        (Proves.hyp (φ := Formula.lift φ.prior) (by simp))) (by subst_eq)

/-- **Course-of-values induction**. -/
theorem Proves.strongInd {Γ : List Formula} (φ : Formula) (h : Proves Γ (∀' (φ.prior ⊃ φ))) :
    Proves Γ (∀' φ) :=
  Proves.impE (Proves.strongInd_imp φ) h

end HA
