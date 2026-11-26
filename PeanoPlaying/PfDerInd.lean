import PeanoPlaying.PfS1

/-!
# Induction over derivations, inside HA

`der_ind`: if every rule application preserves a property `P` of facts
(`P.pat t`: `P` at `t`; the step may also use that the premises are derivable), then every
derivable fact has it. By induction on the
index in a table: the premises of an entry sit at smaller indices, and `β` is
functional (`mod_unique`).
-/

namespace HA
open Tm Formula

/-- `P` at the term `t` (only variable `0` of `P` is meant to occur). -/
def Formula.pat (P : Formula) (t : Tm) : Formula := P.subst (fun _ => t)

@[simp, ha_simps] theorem Formula.pat_subst (P : Formula) (t : Tm) (σ : Nat → Tm) :
    (P.pat t).subst σ = P.pat (t.subst σ) := by
  simp only [Formula.pat, Formula.subst_comp]; rfl

/-- Cut with a stated formula. -/
theorem Proves.have' {Γ : List Formula} (φ : Formula) {ψ : Formula} (h : Proves Γ φ) (k : Proves (φ :: Γ) ψ) :
    Proves Γ ψ := Proves.cut h k

/-- The claim: in a table `(s, t, n)`, the entries below `m ≤ n` satisfy `P`. -/
theorem der_ind_claim (J P : Formula)
    (hstep : [] ⊢ₕ ∀' (∀' (∀' (∀' (Formula.rule J (var 3) (var 2) (var 1) (var 0) ⊃
      (∀' (Formula.fe (var 4) (var 3) (var 2) (var 0) ⊃ P.pat (var 0))) ⊃
      (∀' (Formula.fe (var 4) (var 3) (var 2) (var 0) ⊃ Formula.der J (var 0))) ⊃ P.pat (var 0)))))) :
    [] ⊢ₕ ∀' (∀' (∀' (Formula.tab J (var 2) (var 1) (var 0) ⊃
      ∀' (Formula.lt (var 0) (succ (var 1)) ⊃ ∀' (Formula.fe (var 4) (var 3) (var 1) (var 0) ⊃ P.pat (var 0)))))) := by
  apply Proves.allI; apply Proves.allI; apply Proves.allI; ha_simp
  apply Proves.impI
  apply Proves.ind
  · -- no entry below `0`
    ha_simp
    apply Proves.impI; apply Proves.allI; ha_simp; apply Proves.impI
    unfold Formula.fe
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    apply Proves.andL
    exact Proves.lt_zero (Proves.hyp List.mem_cons_self)
  · ha_simp
    apply Proves.allI; ha_simp
    apply Proves.impI; apply Proves.impI; apply Proves.allI; ha_simp; apply Proves.impI
    -- `y m n t s` are `0 … 4`: `fe(s, t, S m, y)`, `S m < S n`, the claim at `m`, the table
    refine Proves.exE (φ := Formula.lt (var 0) (Tm.lift (succ (var 1))) ⋏
      Formula.beta (Tm.lift (var 4)) (Tm.lift (var 3)) (var 0) (Tm.lift (var 0))) (Proves.hyp List.mem_cons_self) ?_
    ha_simp
    apply Proves.andL
    -- `j y m n t s` are `0 … 5`
    refine Proves.lt_split (Proves.hyp List.mem_cons_self) ?_ ?_
    · -- `j < m`: the claim at `m`
      refine Proves.have' (Formula.lt (var 2) (succ (var 3)))
        (Proves.lt_succ_right (Proves.lt_succ_succ (by ha_hyp))) ?_
      refine Proves.have' (∀' (Formula.fe (var 6) (var 5) (var 3) (var 0) ⊃ P.pat (var 0)))
        (Proves.impE (φ := Formula.lt (var 2) (succ (var 3))) (by ha_hyp) (by ha_hyp)) ?_
      refine Proves.have' (Formula.fe (var 5) (var 4) (var 2) (var 1))
        (Proves.fe_intro (var 0) (by ha_hyp) (by ha_hyp)) ?_
      refine Proves.cut (Proves.allE (t := var 1) (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
      ha_simp
      exact Proves.impE (Proves.hyp List.mem_cons_self) (by ha_hyp)
    · -- `j = m`: the entry at `m`, by the rule
      refine Proves.have' (Formula.lt (var 2) (var 3)) (Proves.lt_succ_succ (by ha_hyp)) ?_
      refine Proves.have' (Formula.lt (var 2) (succ (var 3))) (Proves.lt_succ_right (by ha_hyp)) ?_
      refine Proves.have' (∀' (Formula.fe (var 6) (var 5) (var 3) (var 0) ⊃ P.pat (var 0)))
        (Proves.impE (φ := Formula.lt (var 2) (succ (var 3))) (by ha_hyp) (by ha_hyp)) ?_
      refine Proves.have' (Formula.tab J (var 5) (var 4) (var 2)) (Proves.tab_restrict (n := var 3) (by ha_hyp) (by ha_hyp)) ?_
      refine Proves.have' (∀' (Formula.fe (var 6) (var 5) (var 3) (var 0) ⊃ Formula.der J (var 0))) ?_ ?_
      · apply Proves.allI; ha_simp; apply Proves.impI
        exact Proves.der_intro (s := var 6) (t := var 5) (n := var 3) (by ha_hyp) (by ha_hyp)
      refine Proves.cut (Proves.tab_entry (J := J) (s := var 5) (t := var 4) (n := var 3) (i := var 2)
        (by ha_hyp) (by ha_hyp)) ?_
      ha_simp
      refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
      apply Proves.andL
      -- `x j y m n t s` are `0 … 6`; `β(s, t, m, y)` from `β(s, t, j, y)` and `j = m`
      refine Proves.cut (Proves.eqSubst (φ := Formula.beta (var 7) (var 6) (var 0) (var 3)) (t := var 1)
        (u := var 3) (by ha_hyp) ?_) ?_
      · ha_simp; ha_hyp
      ha_simp
      -- `x = y`
      refine Proves.cut ((((mod_unique.inst1 (mul (succ (var 3)) (var 5))).inst1 (var 6)).inst1 (var 0)).inst1
        (var 2)).ofNil ?_
      ha_simp
      simp only [Formula.beta]
      ha_mp; ha_mp
      -- `P(x)` by the rule, then `P(y)`
      refine Proves.cut ((((hstep.inst1 (var 6)).inst1 (var 5)).inst1 (var 3)).inst1 (var 0)).ofNil ?_
      ha_simp
      ha_mp; ha_mp; ha_mp
      refine Proves.cut (Proves.eqSubst (φ := P.pat (var 0)) (t := var 0) (u := var 2) (by ha_hyp) ?_) ?_
      · ha_simp; ha_hyp
      ha_simp; ha_hyp
theorem der_ind (J P : Formula)
    (hstep : [] ⊢ₕ ∀' (∀' (∀' (∀' (Formula.rule J (var 3) (var 2) (var 1) (var 0) ⊃
      (∀' (Formula.fe (var 4) (var 3) (var 2) (var 0) ⊃ P.pat (var 0))) ⊃
      (∀' (Formula.fe (var 4) (var 3) (var 2) (var 0) ⊃ Formula.der J (var 0))) ⊃ P.pat (var 0)))))) :
    [] ⊢ₕ ∀' (Formula.der J (var 0) ⊃ P.pat (var 0)) := by
  apply Proves.allI; ha_simp
  apply Proves.impI
  unfold Formula.der
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
  refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
  apply Proves.andL
  -- `n t s f` are `0 1 2 3`
  have c := ((((der_ind_claim J P hstep).inst1 (var 2)).inst1 (var 1)).inst1 (var 0))
  ha_simp at c
  refine Proves.cut (Proves.impE c.ofNil (by ha_hyp)) ?_
  refine Proves.cut (Proves.allE (t := var 0) (Proves.hyp List.mem_cons_self)) ?_; ha_simp
  have l := lt_succ_self.inst1 (var 0)
  ha_simp at l
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) l.ofNil) ?_
  refine Proves.cut (Proves.allE (t := var 3) (Proves.hyp List.mem_cons_self)) ?_; ha_simp
  exact Proves.impE (Proves.hyp List.mem_cons_self) (by ha_hyp)

end HA