import PeanoPlaying.PfSub
import PeanoPlaying.PfDeriv

/-!
# Substitution of codes, inside HA: the list facts

Facts about the list relations of `PfSub.lean` (`SOff`, `SNth`, `SComp`,
`SClList`), used by the substitution lemmas of `PfSubst2.lean`, and the
tactics of the substitution files.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

/-- Unfold the proof, local-closure, Tait and substitution tables. -/
macro "s_simp" : tactic => `(tactic| (
  try simp only [KIs, KLC, KFacts, arrP, prodP, rectP, OkH, TyH, LkH, fDerH, okP, tyP, lkP]
  (try pf_simp); (try lc_simp); (try rc_simp); (try su_simp)
  try simp only [fDerH, lv, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.zero_sub]))

macro "s_apply " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  s_simp
  ha_fwd_head))

macro "s_back " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  s_simp
  ha_back_head))

macro "s_have " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  s_simp))

theorem Proves.prenex3 {Γ : List Formula} {A B : Formula} (h : Γ ⊢ₕ ∀' (A ⊃ ∀' ∀' ∀' B)) :
    Γ ⊢ₕ ∀' ∀' ∀' ∀' (A.lift.lift.lift ⊃ B) :=
  Proves.underAll Proves.prenex2 (Proves.prenex h)

theorem Proves.prenex4 {Γ : List Formula} {A B : Formula} (h : Γ ⊢ₕ ∀' (A ⊃ ∀' ∀' ∀' ∀' B)) :
    Γ ⊢ₕ ∀' ∀' ∀' ∀' ∀' (A.lift.lift.lift.lift ⊃ B) :=
  Proves.underAll Proves.prenex3 (Proves.prenex h)

theorem Proves.prenex5 {Γ : List Formula} {A B : Formula} (h : Γ ⊢ₕ ∀' (A ⊃ ∀' ∀' ∀' ∀' ∀' B)) :
    Γ ⊢ₕ ∀' ∀' ∀' ∀' ∀' ∀' (A.lift.lift.lift.lift.lift ⊃ B) :=
  Proves.underAll Proves.prenex4 (Proves.prenex h)

/-- Strong induction on the first variable, with `k` more universal variables
inside the induction: the hypothesis is put in prenex form. -/
syntax "s_ind " num : tactic
macro_rules
  | `(tactic| s_ind 0) => `(tactic| (
      apply Proves.strongInd
      apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
      ha_intros; ha_split))
  | `(tactic| s_ind 1) => `(tactic| (
      apply Proves.strongInd
      apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
      refine Proves.cut (Proves.prenex (#h 0)) (Proves.drop2 ?_); ha_simp
      ha_intros; ha_split))
  | `(tactic| s_ind 2) => `(tactic| (
      apply Proves.strongInd
      apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
      refine Proves.cut (Proves.prenex2 (#h 0)) (Proves.drop2 ?_); ha_simp
      ha_intros; ha_split))
  | `(tactic| s_ind 3) => `(tactic| (
      apply Proves.strongInd
      apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
      refine Proves.cut (Proves.prenex3 (#h 0)) (Proves.drop2 ?_); ha_simp
      ha_intros; ha_split))
  | `(tactic| s_ind 4) => `(tactic| (
      apply Proves.strongInd
      apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
      refine Proves.cut (Proves.prenex4 (#h 0)) (Proves.drop2 ?_); ha_simp
      ha_intros; ha_split))
  | `(tactic| s_ind 5) => `(tactic| (
      apply Proves.strongInd
      apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
      refine Proves.cut (Proves.prenex5 (#h 0)) (Proves.drop2 ?_); ha_simp
      ha_intros; ha_split))

/-! ## Offsets: `SOff d p j` is `p = d + j` -/

set_option maxHeartbeats 4000000 in
theorem off_add : [] ⊢ₕ (∀ₕ d p j, SOff (pv d) (pv p) (pv j) →ₕ p =ₕ tAdd d j) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros; ha_split
    s_apply invSU_off; ha_split
    · ha_ring
    · ha_cc
  · try ha_simp
    ha_intros; ha_split
    s_apply invSU_off; ha_split
    · ha_cc
    · ha_chain
      ha_ring

set_option maxHeartbeats 4000000 in
theorem off_of_add : [] ⊢ₕ (∀ₕ d j, SOff (pv d) (pv (tAdd d j)) (pv j)) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros
    ha_inst ISU_offZ at [var 0]
    s_simp; ha_simp
    refine Proves.cut (φ := add zero (var 0) ≐ var 0) (by ha_ring) ?_
    ha_split; ha_auto
  · try ha_simp
    ha_intros
    -- `j, d` are `0, 1`
    ha_inst ISU_offS at [var 1, add (var 1) (var 0), var 0]
    s_simp; ha_simp
    refine Proves.cut (Proves.allE (t := var 0) (#h 1)) ?_; ha_simp
    refine Proves.cut (Proves.impE (#h 1) (#h 0)) ?_
    refine Proves.cut (φ := add (succ (var 1)) (var 0) ≐ succ (add (var 1) (var 0))) (by ha_ring) ?_
    ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem off_lt : [] ⊢ₕ (∀ₕ d p j, p <ₕ d →ₕ SOff (pv d) (pv p) (pv j) →ₕ ⊥ₕ) 0 := by
  s_simp; ha_intros
  -- `j, p, d` are `0, 1, 2`
  ha_inst off_add at [var 2, var 1, var 0]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  unfold Formula.lt
  refine Proves.exE (#h 3) ?_; ha_simp
  -- `k, j, p, d` are `0, …, 3`: `p + S k = d`, `p = d + j`
  exact Proves.absurd_succ (Proves.cancel (a := succ (add (var 1) (var 0))) (b := zero) (c := var 3) (by ha_ring))

set_option maxHeartbeats 4000000 in
theorem off_fun : [] ⊢ₕ (∀ₕ d p j j', SOff (pv d) (pv p) (pv j) →ₕ SOff (pv d) (pv p) (pv j') →ₕ j =ₕ j') 0 := by
  s_simp; ha_intros
  -- `j', j, p, d` are `0, 1, 2, 3`
  ha_inst off_add at [var 3, var 2, var 1]
  ha_inst off_add at [var 3, var 2, var 0]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 1) (#h 3)) ?_
  refine Proves.cut (Proves.impE (#h 1) (#h 3)) ?_
  exact Proves.cancel (a := var 1) (b := var 0) (c := var 3) (by ha_ring)

set_option maxHeartbeats 4000000 in
theorem off_refl : [] ⊢ₕ (∀ₕ d, SOff (pv d) (pv d) (pn 0)) 0 := by
  s_simp; ha_intros
  ha_inst off_of_add at [var 0, zero]
  s_simp; ha_simp
  refine Proves.cut (φ := add (var 0) zero ≐ var 0) (by ha_ring) ?_
  ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem off_shift : [] ⊢ₕ (∀ₕ d p j, SOff (ps (pv d)) (pv p) (pv j) →ₕ SOff (pv d) (pv p) (ps (pv j))) 0 := by
  s_simp; ha_intros
  -- `j, p, d` are `0, 1, 2`
  ha_inst off_add at [succ (var 2), var 1, var 0]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  ha_inst off_of_add at [var 2, succ (var 0)]
  s_simp; ha_simp
  refine Proves.cut (φ := add (var 2) (succ (var 0)) ≐ var 1) (by ha_ring) ?_
  ha_split; ha_auto

/-- `d < k < S d` is impossible. -/
theorem lt_succ_clash : [] ⊢ₕ (∀ₕ d k, d <ₕ k →ₕ k <ₕ tS d →ₕ ⊥ₕ) 0 := by
  s_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 1) ?_; ha_simp
  refine Proves.exE (#h 1) ?_; ha_simp
  -- `b, a, k, d` are `0, …, 3`: `d + S a = k`, `k + S b = S d`
  exact Proves.absurd_succ (Proves.cancel (a := succ (add (var 1) (var 0))) (b := zero) (c := succ (var 3)) (by ha_ring))

/-! ## List entries -/

set_option maxHeartbeats 4000000 in
theorem nth_z : [] ⊢ₕ (∀ₕ σ w, SNth (pv σ) (pn 0) (pv w) →ₕ ∃ₕ σ', fIsF σ (cnsP (pv w) (pv σ'))) 0 := by
  s_simp; ha_intros; ha_split
  s_apply invSU_nth; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem nth_s : [] ⊢ₕ (∀ₕ σ j w, SNth (pv σ) (ps (pv j)) (pv w) →ₕ
    ∃ₕ y σ', fIsF σ (cnsP (pv y) (pv σ')) ∧ₕ SNth (pv σ') (pv j) (pv w)) 0 := by
  s_simp; ha_intros; ha_split
  s_apply invSU_nth; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem cp_cons : [] ⊢ₕ (∀ₕ σ ρ τ k ρ', SComp (pv σ) (pv ρ) (pv τ) →ₕ fIsF ρ (cnsP (pv k) (pv ρ')) →ₕ
    ∃ₕ w τ', fIsF τ (cnsP (pv w) (pv τ')) ∧ₕ SNth (pv σ) (pv k) (pv w) ∧ₕ SComp (pv σ) (pv ρ') (pv τ')) 0 := by
  s_simp; ha_intros; ha_split
  s_apply invSU_cp; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem nth_fun : [] ⊢ₕ (∀ₕ j σ w w', SNth (pv σ) (pv j) (pv w) →ₕ SNth (pv σ) (pv j) (pv w') →ₕ w =ₕ w') 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros; ha_split
    s_apply nth_z; ha_split; s_apply nth_z; ha_split; ha_cc
  · try ha_simp
    ha_intros; ha_split
    s_apply nth_s; ha_split; s_apply nth_s; ha_split; ha_chain

set_option maxHeartbeats 4000000 in
/-- `nth (σ ∘ ρ) j = nth σ (nth ρ j)`. -/
theorem comp_nth : [] ⊢ₕ (∀ₕ j ρ σ τ k w,
    SComp (pv σ) (pv ρ) (pv τ) →ₕ SNth (pv ρ) (pv j) (pv k) →ₕ SNth (pv σ) (pv k) (pv w) →ₕ
    SNth (pv τ) (pv j) (pv w)) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros; ha_split
    s_apply nth_z; ha_split
    s_apply cp_cons; ha_split
    s_have nth_fun; ha_chain
    s_back ISU_nthZ
  · try ha_simp
    ha_intros; ha_split
    s_apply nth_s; ha_split
    s_apply cp_cons; ha_split
    ha_chain
    s_back ISU_nthS

set_option maxHeartbeats 4000000 in
theorem nth_single : [] ⊢ₕ (∀ₕ c u j w, SNth (pv c) (pv j) (pv w) →ₕ fIsF c (cnsP (pv u) (pn 0)) →ₕ
    j =ₕ tZ ∧ₕ w =ₕ u) 0 := by
  s_simp; ha_intros; ha_split
  s_apply invSU_nth; ha_split
  · ha_auto
  · s_apply invSU_nth; ha_split
    all_goals ha_cc

/-! ## Closed terms -/

set_option maxHeartbeats 4000000 in
theorem cll_cons : [] ⊢ₕ (∀ₕ σ w σ', SClList (pv σ) →ₕ fIsF σ (cnsP (pv w) (pv σ')) →ₕ
    SClTm (pv w) ∧ₕ SClList (pv σ')) 0 := by
  s_simp; ha_intros; ha_split
  s_apply invSU_cll; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem cl_nth : [] ⊢ₕ (∀ₕ j σ w, SClList (pv σ) →ₕ SNth (pv σ) (pv j) (pv w) →ₕ SClTm (pv w)) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros; ha_split
    s_apply nth_z; ha_split
    s_apply cll_cons; ha_split; ha_auto
  · try ha_simp
    ha_intros; ha_split
    s_apply nth_s; ha_split
    s_apply cll_cons; ha_split
    ha_back_any

set_option maxHeartbeats 4000000 in
/-- `ClosedTm` (of the proof table) gives `SClTm`. -/
theorem ct_cl : [] ⊢ₕ (∀ₕ t, ClosedTm (pv t) →ₕ SClTm (pv t)) 0 := by
  s_simp
  s_ind 0
  t_apply inv_ct
  ha_split
  · s_back ISU_clPv
  · s_back ISU_clZ
  all_goals
    t_have lt_ofNil_inner
    t_have lt_ofNil_snd
    ha_chain
    first | s_back ISU_clS | s_back ISU_clA | s_back ISU_clM
    all_goals ha_back_any

end PC
