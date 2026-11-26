import PeanoPlaying.PfRC
import PeanoPlaying.PfTot

/-!
# Basic facts for formalized Tait

Totality and closure of the code tables of `PfRC.lean`, and generic proof
building (fresh-parameter `∀I`/`∃E`, `∀E` at closed terms).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

/-! ## The fixed codes, as seen by the internal proofs -/

/-- `K` unpacks into the fixed codes `n ap fs sn cl sb wh`. -/
def KIs (K n ap fs sn cl sb wh : T) : F :=
  fIsF K (kP (pv n) (pv ap) (pv fs) (pv sn) (pv cl) (pv sb) (pv wh))

/-- The fixed codes are locally closed (each has as many dangling indices as arguments). -/
def KLC (n ap fs sn cl sb wh : T) : F :=
  fAnds [LocClosedFm (pn 1) (pv n), LocClosedFm (pn 3) (pv ap), LocClosedFm (pn 2) (pv fs),
    LocClosedFm (pn 2) (pv sn), LocClosedFm (pn 1) (pv cl), LocClosedFm (pn 3) (pv sb),
    LocClosedFm (pn 2) (pv wh)]

/-- What the internal proofs need to know about the fixed codes. TODO: add
`Pr` of each fixed object-level lemma as it comes up (substitution
commutation for closed terms, inversion of `Sb` on each constructor,
`β`, shifting a closed term, …). -/
def KFacts (K : T) : F :=
  ∃ₕ n ap fs sn cl sb wh, KIs K n ap fs sn cl sb wh ∧ₕ KLC n ap fs sn cl sb wh ∧ₕ
    -- `Red_nat` is closed under weak-head expansion: `∀z. (∃r. z ⟶wh r ∧ Red_nat(r)) ⊃ Red_nat(z)`
    Deriv (pn 0) (allP (impP (exP (andP (pv wh) (pv n))) (pv n)))

/-- Unfold any of the proof, local-closure and Tait tables. -/
macro "t_simp" : tactic => `(tactic| (
  try simp only [KIs, KLC, KFacts, arrP, prodP, rectP, OkH, TyH, LkH, fDerH, okP, tyP, lkP]
  first
    | (pf_simp; (try lc_simp); (try rc_simp))
    | (lc_simp; (try rc_simp))
    | rc_simp
  try simp only [fDerH, lv, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.zero_sub]))

macro "t_apply " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  t_simp
  ha_fwd_head))

macro "t_back " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  t_simp
  ha_back_head))

macro "t_have " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  t_simp))

/-- Add a closed lemma that is not in the DSL. -/
macro "t_have' " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  try ha_simp))

/-! ## Numerals -/

set_option maxHeartbeats 4000000 in
theorem numCode_tot : [] ⊢ₕ (∀ₕ x, ∃ₕ t, NumCode (pv x) (pv t)) 0 := by
  t_simp
  apply Proves.ind
  · try ha_simp
    t_back IRC_ncZ
  · try ha_simp
    ha_intros; ha_split
    t_back IRC_ncS

set_option maxHeartbeats 4000000 in
theorem numCode_closed : [] ⊢ₕ (∀ₕ t x, NumCode (pv x) (pv t) →ₕ ClosedTm (pv t)) 0 := by
  t_simp
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
  ha_intros; ha_split
  t_apply invRC_nc
  ha_split
  · t_back I_ctZ
  · t_have lt_ofNil_snd; ha_chain
    t_back I_ctS
    all_goals ha_back_any

/-! ## Local closure -/

/-- Prenex form: `∀y. (A ⊃ ∀k. B)` gives `∀y k. (A ⊃ B)`. Lets `ha_back` use an
induction hypothesis `∀y < x. ∀k. …` directly. -/
theorem Proves.prenex {Γ : List Formula} {A B : Formula} (h : Γ ⊢ₕ ∀' (A ⊃ ∀' B)) :
    Γ ⊢ₕ ∀' ∀' (A.lift ⊃ B) := by
  apply Proves.allI; apply Proves.allI; apply Proves.impI
  have h2 : ((Γ.map Formula.lift).map Formula.lift) ⊢ₕ
      ∀' (A.subst (Tm.up (fun k => var (k + 2))) ⊃
        ∀' (B.subst (Tm.up (Tm.up (fun k => var (k + 2)))))) :=
    Proves.cast h.lift.lift (by subst_eq)
  have h3 : ((Γ.map Formula.lift).map Formula.lift) ⊢ₕ
      (A.lift ⊃ ∀' (B.subst (Tm.scons (var 0) (Tm.scons (var 2) (fun k => var (k + 3)))))) :=
    Proves.cast (Proves.allE (t := var 1) h2) (by subst_eq)
  have h4 : (A.lift :: (Γ.map Formula.lift).map Formula.lift) ⊢ₕ
      ∀' (B.subst (Tm.scons (var 0) (Tm.scons (var 2) (fun k => var (k + 3))))) :=
    Proves.impE h3.wk (Proves.hyp List.mem_cons_self)
  have e : (B.subst (Tm.scons (var 0) (Tm.scons (var 2) (fun k => var (k + 3))))).inst (var 0) = B := by
    conv => rhs; rw [← Formula.subst_var B]
    subst_eq
  exact e ▸ Proves.allE (t := var 0) h4

/-- Map a derivation transformer under a `∀`. -/
theorem Proves.underAll {Γ : List Formula} {X Y : Formula}
    (f : ∀ {Δ : List Formula}, (Δ ⊢ₕ X) → (Δ ⊢ₕ Y)) (h : Γ ⊢ₕ ∀' X) : Γ ⊢ₕ ∀' Y := by
  apply Proves.allI
  have e : (X.subst (Tm.up Tm.shift)).inst (var 0) = X := by
    conv => rhs; rw [← Formula.subst_var X]
    subst_eq
  exact f (e ▸ Proves.allE (t := var 0) (Proves.cast h.lift (by subst_eq)))

/-- Prenex form with two inner quantifiers. -/
theorem Proves.prenex2 {Γ : List Formula} {A B : Formula} (h : Γ ⊢ₕ ∀' (A ⊃ ∀' ∀' B)) :
    Γ ⊢ₕ ∀' ∀' ∀' (A.lift.lift ⊃ B) :=
  Proves.underAll Proves.prenex (Proves.prenex h)

/-- Strong induction on the first variable. -/
macro "t_ind" : tactic => `(tactic| (
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
  ha_intros; ha_split))

/-- Strong induction, with two universal variables inside the induction. -/
macro "t_ind3" : tactic => `(tactic| (
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
  refine Proves.cut (Proves.prenex2 (#h 0)) (Proves.drop2 ?_); ha_simp
  ha_intros; ha_split))

/-- Strong induction on the first variable, when the second is universal in the
induction (it changes under binders): the hypothesis is put in prenex form. -/
macro "t_ind2" : tactic => `(tactic| (
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
  refine Proves.cut (Proves.prenex (#h 0)) (Proves.drop2 ?_); ha_simp
  ha_intros; ha_split))

theorem lt_succ_r : [] ⊢ₕ (∀ₕ j k, j <ₕ k →ₕ j <ₕ tS k) 0 := by
  t_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exI (t := succ (var 0)) ?_; ha_simp
  ha_ring

set_option maxHeartbeats 4000000 in
/-- Closed terms are locally closed at every level. -/
theorem ct_lc : [] ⊢ₕ (∀ₕ t k, ClosedTm (pv t) →ₕ LocClosedTm (pv k) (pv t)) 0 := by
  t_simp
  t_ind
  t_apply inv_ct
  ha_split
  · t_back ILC_lcPv
  · t_back ILC_lcZ
  all_goals
    t_have lt_ofNil_inner
    t_have lt_ofNil_snd
    ha_chain
    first | t_back ILC_lcS | t_back ILC_lcA | t_back ILC_lcM
    all_goals ha_back_any

theorem sz_s : [] ⊢ₕ (∀ₕ c w, fIsF c (sP (pv w)) →ₕ w <ₕ c) 0 := by
  t_simp; ha_intros; ha_split
  t_apply lt_ofNil_snd; ha_auto

theorem sz_a : [] ⊢ₕ (∀ₕ c w u, fIsF c (aP (pv w) (pv u)) →ₕ w <ₕ c ∧ₕ u <ₕ c) 0 := by
  t_simp; ha_intros; ha_split
  t_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_m : [] ⊢ₕ (∀ₕ c w u, fIsF c (mP (pv w) (pv u)) →ₕ w <ₕ c ∧ₕ u <ₕ c) 0 := by
  t_simp; ha_intros; ha_split
  t_apply lt_ofNil_inner; ha_split; ha_auto

theorem lcBv_succ : [] ⊢ₕ (∀ₕ k j c0,
    fIsF c0 (bvP (pv j)) →ₕ j <ₕ k →ₕ LocClosedTm (ps (pv k)) (pv c0)) 0 := by
  t_simp; ha_intros
  -- `c0, j, k` are `0, 1, 2`; one instance of `lt_succ_r` (chaining it loops)
  ha_inst lt_succ_r at [var 1, var 2]
  t_simp; ha_split
  refine Proves.cut (Proves.impE (#h 2) (#h 3)) ?_
  t_back ILC_lcBv

set_option maxHeartbeats 4000000 in
/-- Local closure is monotone in the level. (No `ha_chain` here: the induction
hypothesis would chain forever.) -/
theorem lct_succ : [] ⊢ₕ (∀ₕ t k, LocClosedTm (pv k) (pv t) →ₕ LocClosedTm (ps (pv k)) (pv t)) 0 := by
  t_simp
  t_ind2
  t_apply invLC_lct
  ha_split
  · t_back lcBv_succ
  · t_back ILC_lcPv
  · t_back ILC_lcZ
  · t_apply sz_s
    t_back ILC_lcS
    all_goals ha_back_any
  · t_apply sz_a; ha_split
    t_back ILC_lcA
    all_goals ha_back_any
  · t_apply sz_m; ha_split
    t_back ILC_lcM
    all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem lcf_succ : [] ⊢ₕ (∀ₕ φ k, LocClosedFm (pv k) (pv φ) →ₕ LocClosedFm (ps (pv k)) (pv φ)) 0 := by
  t_simp
  t_ind2
  t_apply invLC_lcf
  ha_split
  · t_back ILC_lcEq
    all_goals t_back lct_succ
  · t_back ILC_lcBot
  · t_apply sz_and; ha_split
    t_back ILC_lcAnd
    all_goals ha_back_any
  · t_apply sz_or; ha_split
    t_back ILC_lcOr
    all_goals ha_back_any
  · t_apply sz_imp; ha_split
    t_back ILC_lcImp
    all_goals ha_back_any
  · t_apply sz_ex
    t_back ILC_lcEx
    all_goals ha_back_any
  · t_apply sz_all
    t_back ILC_lcAll
    all_goals ha_back_any

/-! Inversion of local closure by the shape of the code. -/

theorem lc_inv_bv : [] ⊢ₕ (∀ₕ k t j,
    fIsF t (bvP (pv j)) →ₕ LocClosedTm (pv k) (pv t) →ₕ j <ₕ k) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lct; ha_split
  all_goals ha_cc

theorem lc_inv_s : [] ⊢ₕ (∀ₕ k t w,
    fIsF t (sP (pv w)) →ₕ LocClosedTm (pv k) (pv t) →ₕ LocClosedTm (pv k) (pv w)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lct; ha_split
  all_goals first | ha_cc | ha_auto

theorem lc_inv_a : [] ⊢ₕ (∀ₕ k t w v,
    fIsF t (aP (pv w) (pv v)) →ₕ LocClosedTm (pv k) (pv t) →ₕ
    LocClosedTm (pv k) (pv w) ∧ₕ LocClosedTm (pv k) (pv v)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lct; ha_split
  all_goals first | ha_cc | ha_auto

theorem lc_inv_m : [] ⊢ₕ (∀ₕ k t w v,
    fIsF t (mP (pv w) (pv v)) →ₕ LocClosedTm (pv k) (pv t) →ₕ
    LocClosedTm (pv k) (pv w) ∧ₕ LocClosedTm (pv k) (pv v)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lct; ha_split
  all_goals first | ha_cc | ha_auto

set_option maxHeartbeats 4000000 in
/-- Opening a term with a closed term lowers the closure level. (`d`, `u` are
fixed in the induction on `t`.) -/
theorem open_lct : [] ⊢ₕ (∀ₕ d u t r,
    LocClosedTm (ps (pv d)) (pv t) →ₕ ClosedTm (pv u) →ₕ OpenTm (pv d) (pv t) (pv u) (pv r) →ₕ
    LocClosedTm (pv d) (pv r)) 0 := by
  t_simp
  apply Proves.allI; ha_simp
  apply Proves.allI; ha_simp
  t_ind2
  t_apply inv_ot
  ha_split
  · -- `bv k`, `k < d`
    t_back ILC_lcBv
  · -- `bv k`, `d < k`: but `k < S d`
    t_have lc_inv_bv; ha_chain
    t_have lt_bvd; t_have' lt_irrefl; ha_chain
  · -- `bv d` becomes `u`
    t_back ct_lc
  · t_back ILC_lcPv
  · t_back ILC_lcZ
  · t_have lc_inv_s; ha_chain
    t_have sz_s; ha_chain
    t_back ILC_lcS
  · t_have lc_inv_a; ha_chain
    t_have sz_a; ha_chain
    t_back ILC_lcA
  · t_have lc_inv_m; ha_chain
    t_have sz_m; ha_chain
    t_back ILC_lcM

/-! Inversion of formula local closure by shape. -/

theorem lcf_inv_eq : [] ⊢ₕ (∀ₕ k φ w v,
    fIsF φ (eqP (pv w) (pv v)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ
    LocClosedTm (pv k) (pv w) ∧ₕ LocClosedTm (pv k) (pv v)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lcf; ha_split
  all_goals first | ha_cc | ha_auto

theorem lcf_inv_and : [] ⊢ₕ (∀ₕ k φ ψ χ,
    fIsF φ (andP (pv ψ) (pv χ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ
    LocClosedFm (pv k) (pv ψ) ∧ₕ LocClosedFm (pv k) (pv χ)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lcf; ha_split
  all_goals first | ha_cc | ha_auto

theorem lcf_inv_or : [] ⊢ₕ (∀ₕ k φ ψ χ,
    fIsF φ (orP (pv ψ) (pv χ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ
    LocClosedFm (pv k) (pv ψ) ∧ₕ LocClosedFm (pv k) (pv χ)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lcf; ha_split
  all_goals first | ha_cc | ha_auto

theorem lcf_inv_imp : [] ⊢ₕ (∀ₕ k φ ψ χ,
    fIsF φ (impP (pv ψ) (pv χ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ
    LocClosedFm (pv k) (pv ψ) ∧ₕ LocClosedFm (pv k) (pv χ)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lcf; ha_split
  all_goals first | ha_cc | ha_auto

theorem lcf_inv_ex : [] ⊢ₕ (∀ₕ k φ ψ,
    fIsF φ (exP (pv ψ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ LocClosedFm (ps (pv k)) (pv ψ)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lcf; ha_split
  all_goals first | ha_cc | ha_auto

theorem lcf_inv_all : [] ⊢ₕ (∀ₕ k φ ψ,
    fIsF φ (allP (pv ψ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ LocClosedFm (ps (pv k)) (pv ψ)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply invLC_lcf; ha_split
  all_goals first | ha_cc | ha_auto

set_option maxHeartbeats 4000000 in
/-- Opening a formula with a closed term lowers the closure level. -/
theorem open_lc : [] ⊢ₕ (∀ₕ t φ d φ',
    LocClosedFm (ps (pv d)) (pv φ) →ₕ ClosedTm (pv t) →ₕ OpenFm (pv d) (pv φ) (pv t) (pv φ') →ₕ
    LocClosedFm (pv d) (pv φ')) 0 := by
  t_simp
  apply Proves.allI; ha_simp
  t_ind3
  t_apply inv_of
  ha_split
  · t_have lcf_inv_eq; ha_chain
    t_have open_lct; ha_chain
    t_back ILC_lcEq
  · t_back ILC_lcBot
  · t_have lcf_inv_and; ha_chain
    t_have sz_and; ha_chain
    t_back ILC_lcAnd
  · t_have lcf_inv_or; ha_chain
    t_have sz_or; ha_chain
    t_back ILC_lcOr
  · t_have lcf_inv_imp; ha_chain
    t_have sz_imp; ha_chain
    t_back ILC_lcImp
  · t_have lcf_inv_ex; ha_chain
    t_have sz_ex; ha_chain
    t_back ILC_lcEx
  · t_have lcf_inv_all; ha_chain
    t_have sz_all; ha_chain
    t_back ILC_lcAll

/-! ## Generic proof building -/

theorem fresh2 : [] ⊢ₕ (∀ₕ G φ, ∃ₕ a, G <ₕ a ∧ₕ φ <ₕ a) 0 := by
  t_simp; ha_intros
  -- `φ, G` are `0, 1`; take `a = S (G + φ)`
  refine Proves.exI (t := succ (add (var 1) (var 0))) ?_; ha_simp
  unfold Formula.lt
  apply Proves.andI
  · refine Proves.exI (t := var 0) ?_; ha_simp; ha_ring
  · refine Proves.exI (t := var 1) ?_; ha_simp; ha_ring

theorem pv_tot : [] ⊢ₕ (∀ₕ a, ∃ₕ c, fIsF c (pvP (pv a))) 0 := by
  t_simp; ha_intros
  ha_newpair; ha_split; ha_auto

set_option maxHeartbeats 4000000 in
/-- `∀E` at a closed term. -/
theorem deriv_allE : [] ⊢ₕ (∀ₕ G φ c t φ',
    fIsF c (allP (pv φ)) →ₕ Deriv (pv G) (pv c) →ₕ ClosedTm (pv t) →ₕ
    OpenFm (pn 0) (pv φ) (pv t) (pv φ') →ₕ Deriv (pv G) (pv φ')) 0 := by
  t_simp; ha_intros; ha_split
  t_have I_ocI; ha_chain
  t_back I_allE

set_option maxHeartbeats 4000000 in
/-- `∀I` with the fresh parameter chosen for the caller. -/
theorem deriv_allI : [] ⊢ₕ (∀ₕ G φ k c,
    fIsF c (allP (pv φ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ
    (∀ₕ a φ', G <ₕ a →ₕ φ <ₕ a →ₕ OpenFm (pn 0) (pv φ) (pvP (pv a)) (pv φ') →ₕ Deriv (pv G) (pv φ')) →ₕ
    Deriv (pv G) (pv c)) 0 := by
  t_simp; ha_intros
  -- `c, k, φ, G` are `0, 1, 2, 3`
  ha_inst fresh2 at [var 3, var 2]
  t_simp; ha_split
  -- `a, k, φ, G` are `1, 5, 6, 7`: the code `c₁ = ⟨1, a⟩`, then `φ' = φ[c₁]`
  ha_inst pv_tot at [var 1]
  t_simp; ha_simp; ha_split
  -- `c₁, k, φ` are `1, 7, 8`
  ha_inst of_tot at [var 1, var 8, var 7, zero]
  t_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (by ha_auto)) (Proves.drop2 ?_)
  ha_split
  t_back I_allI
  all_goals ha_back_any

theorem cns_tot : [] ⊢ₕ (∀ₕ φ G, ∃ₕ c, fIsF c (cnsP (pv φ) (pv G))) 0 := by
  t_simp; ha_intros
  ha_newpair; ha_split
  -- `p = ⟨φ, G⟩` is `0`; the code is `S p`
  refine Proves.exI (t := succ (var 0)) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  ha_auto

theorem fresh3 : [] ⊢ₕ (∀ₕ G φ ψ, ∃ₕ a, G <ₕ a ∧ₕ φ <ₕ a ∧ₕ ψ <ₕ a) 0 := by
  t_simp; ha_intros
  -- `ψ, φ, G` are `0, 1, 2`; take `a = S (G + φ + ψ)`
  refine Proves.exI (t := succ (add (add (var 2) (var 1)) (var 0))) ?_; ha_simp
  unfold Formula.lt
  apply Proves.andI
  · refine Proves.exI (t := add (var 1) (var 0)) ?_; ha_simp; ha_ring
  apply Proves.andI
  · refine Proves.exI (t := add (var 2) (var 0)) ?_; ha_simp; ha_ring
  · refine Proves.exI (t := add (var 2) (var 1)) ?_; ha_simp; ha_ring

set_option maxHeartbeats 4000000 in
/-- `∃E` with the fresh parameter chosen for the caller. -/
theorem deriv_exE : [] ⊢ₕ (∀ₕ G φ ψ k c,
    fIsF c (exP (pv φ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ Deriv (pv G) (pv c) →ₕ
    (∀ₕ a φ' G', G <ₕ a →ₕ φ <ₕ a →ₕ ψ <ₕ a →ₕ OpenFm (pn 0) (pv φ) (pvP (pv a)) (pv φ') →ₕ
      fIsF G' (cnsP (pv φ') (pv G)) →ₕ Deriv (pv G') (pv ψ)) →ₕ
    Deriv (pv G) (pv ψ)) 0 := by
  t_simp; ha_intros
  -- `c, k, ψ, φ, G` are `0, …, 4`
  ha_inst fresh3 at [var 4, var 3, var 2]
  t_simp; ha_split
  -- `a` is `3`: the code `c₁ = ⟨1, a⟩`, then `φ' = φ[c₁]`
  ha_inst pv_tot at [var 3]
  t_simp; ha_simp; ha_split
  -- `c₁, k, φ` are `1, 9, 11`
  ha_inst of_tot at [var 1, var 11, var 9, zero]
  t_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (by ha_auto)) (Proves.drop2 ?_)
  ha_split
  -- `φ', G` are `4, 17`: the context code `φ' :: G`
  ha_inst cns_tot at [var 4, var 17]
  t_simp; ha_simp; ha_split
  t_back I_exE
  all_goals ha_back_any

/-! ## The code tables are total, and their codes locally closed -/

set_option maxHeartbeats 4000000 in
/-- Inversion of `OkH`: the type codes. -/
theorem ok_inv : [] ⊢ₕ (∀ₕ A, OkH (pv A) →ₕ
    A =ₕ tZ ∨ₕ (∃ₕ X Y, fIsF A (arrP (pv X) (pv Y)) ∧ₕ OkH (pv X) ∧ₕ OkH (pv Y)) ∨ₕ
    ∃ₕ X Y, fIsF A (prodP (pv X) (pv Y)) ∧ₕ OkH (pv X) ∧ₕ OkH (pv Y)) 0 := by
  dsl_simp
  apply HA.Proves.allI; apply HA.Proves.impI; ha_simp
  inv_tac

theorem sz_arr : [] ⊢ₕ (∀ₕ c X Y, fIsF c (arrP (pv X) (pv Y)) →ₕ X <ₕ c ∧ₕ Y <ₕ c) 0 := by
  t_simp; ha_intros; ha_split
  t_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_prod : [] ⊢ₕ (∀ₕ c X Y, fIsF c (prodP (pv X) (pv Y)) →ₕ X <ₕ c ∧ₕ Y <ₕ c) 0 := by
  t_simp; ha_intros; ha_split
  t_apply lt_ofNil_inner; ha_split; ha_auto

/-- Add a fresh `p = ⟨a, b⟩` (as variable `0`). -/
macro "t_pair " a:term:max b:term:max : tactic => `(tactic| (
  refine Proves.cut (Proves.pair_ex $a $b) ?_
  apply Proves.exL; try ha_simp))

/-- `tg! n`: the numeral `n` as an explicit `succ` chain (so `ha_simp` sees through it). -/
syntax "tg! " num : term
macro_rules
  | `(tg! $n) => do
    let k := n.getNat
    let mut t ← `(HA.Tm.zero)
    for _ in [0:k] do
      t ← `(HA.Tm.succ $t)
    return t

/-- The codes of `Red_{A→B}` and `Red_{A×B}` exist (stated with premises, so
that `ha_chain` builds them before `IRC_rcArr`/`IRC_rcProd` are applied). -/
theorem arrCode_tot : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh X Y ρ σ,
    KIs K n ap fs sn cl sb wh →ₕ RedCode (pv K) (pv X) (pv ρ) →ₕ RedCode (pv K) (pv Y) (pv σ) →ₕ
    ∃ₕ c, fIsF c (allP (impP (pv cl) (impP (pv ρ) (allP (impP (pv ap) (pv σ))))))) 0 := by
  t_simp; ha_intros
  -- `σ, ρ, cl, ap` are `0, 1, 6, 9`; build the code inside out
  t_pair (var 9) (var 0)
  t_pair (tg! 4) (var 0)
  t_pair (tg! 6) (var 0)
  t_pair (var 4) (var 0)
  t_pair (tg! 4) (var 0)
  t_pair (var 11) (var 0)
  t_pair (tg! 4) (var 0)
  t_pair (tg! 6) (var 0)
  ha_split
  ha_auto

theorem prodCode_tot : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh X Y ρ σ,
    KIs K n ap fs sn cl sb wh →ₕ RedCode (pv K) (pv X) (pv ρ) →ₕ RedCode (pv K) (pv Y) (pv σ) →ₕ
    ∃ₕ c, fIsF c (andP (allP (impP (pv fs) (pv ρ))) (allP (impP (pv sn) (pv σ))))) 0 := by
  t_simp; ha_intros
  -- `σ, ρ, sn, fs` are `0, 1, 7, 8`
  t_pair (var 8) (var 1)
  t_pair (tg! 4) (var 0)
  t_pair (tg! 6) (var 0)
  t_pair (var 10) (var 3)
  t_pair (tg! 4) (var 0)
  t_pair (tg! 6) (var 0)
  t_pair (var 3) (var 0)
  t_pair (tg! 2) (var 0)
  ha_split
  ha_auto

set_option maxHeartbeats 4000000 in
/-- The `→` case of `redCode_tot`, in a small context. -/
theorem rc_arr_case : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh A X Y ρ σ,
    KIs K n ap fs sn cl sb wh →ₕ fIsF A (arrP (pv X) (pv Y)) →ₕ
    RedCode (pv K) (pv X) (pv ρ) →ₕ RedCode (pv K) (pv Y) (pv σ) →ₕ
    ∃ₕ c, RedCode (pv K) (pv A) (pv c)) 0 := by
  t_simp; ha_intros; ha_split
  t_have arrCode_tot; ha_chain
  t_back IRC_rcArr

set_option maxHeartbeats 4000000 in
/-- The `×` case of `redCode_tot`, in a small context. -/
theorem rc_prod_case : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh A X Y ρ σ,
    KIs K n ap fs sn cl sb wh →ₕ fIsF A (prodP (pv X) (pv Y)) →ₕ
    RedCode (pv K) (pv X) (pv ρ) →ₕ RedCode (pv K) (pv Y) (pv σ) →ₕ
    ∃ₕ c, RedCode (pv K) (pv A) (pv c)) 0 := by
  t_simp; ha_intros; ha_split
  t_have prodCode_tot; ha_chain
  t_back IRC_rcProd

set_option maxHeartbeats 4000000 in
theorem redCode_tot : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh, KIs K n ap fs sn cl sb wh →ₕ
    ∀ₕ A, OkH (pv A) →ₕ ∃ₕ ρ, RedCode (pv K) (pv A) (pv ρ)) 0 := by
  t_simp
  iterate 8 (apply Proves.allI; try ha_simp)
  apply Proves.impI; try ha_simp
  t_ind
  t_apply ok_inv
  ha_split
  · t_have IRC_rcNat; ha_chain; ha_auto
  · t_have sz_arr; ha_chain
    t_back rc_arr_case
  · t_have sz_prod; ha_chain
    t_back rc_prod_case

/-- `⟨a, b⟩ = z` gives `b < S z`. -/
theorem pair_lt_succ : [] ⊢ₕ ∀' (∀' (∀' (Formula.pair (var 2) (var 1) (var 0) ⊃
    Formula.lt (var 1) (succ (var 0))))) := by
  apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.impI
  refine Proves.exE (Proves.pair_le (Proves.hyp List.mem_cons_self)) ?_; ha_simp
  -- `k, z, b, a` are `0, 1, 2, 3`, and `a + b + k = z`
  unfold Formula.lt
  refine Proves.exI (t := add (var 3) (var 0)) ?_; ha_simp
  ha_ring

theorem sz_cns : [] ⊢ₕ (∀ₕ c A G, fIsF c (cnsP (pv A) (pv G)) →ₕ G <ₕ c) 0 := by
  t_simp; ha_intros; ha_split
  t_have' pair_lt_succ; ha_chain

/-- Close a local-closure goal from the context (chain the induction hypothesis
first), the `ILC` rules and monotonicity. -/
syntax "lc_close" : tactic
macro_rules
  | `(tactic| lc_close) => `(tactic| first
    | (ha_auto; done)
    | (t_back ILC_lcAll; all_goals lc_close)
    | (t_back ILC_lcImp; all_goals lc_close)
    | (t_back ILC_lcAnd; all_goals lc_close)
    | (t_back lcf_succ; all_goals lc_close))

set_option maxHeartbeats 4000000 in
theorem lc_arrCode : [] ⊢ₕ (∀ₕ cl ρ ap σ c,
    LocClosedFm (pn 1) (pv cl) →ₕ LocClosedFm (pn 1) (pv ρ) →ₕ LocClosedFm (pn 3) (pv ap) →ₕ
    LocClosedFm (pn 1) (pv σ) →ₕ
    fIsF c (allP (impP (pv cl) (impP (pv ρ) (allP (impP (pv ap) (pv σ)))))) →ₕ LocClosedFm (pn 1) (pv c)) 0 := by
  t_simp; ha_intros; ha_split
  lc_close

set_option maxHeartbeats 4000000 in
theorem lc_prodCode : [] ⊢ₕ (∀ₕ fs ρ sn σ c,
    LocClosedFm (pn 2) (pv fs) →ₕ LocClosedFm (pn 1) (pv ρ) →ₕ LocClosedFm (pn 2) (pv sn) →ₕ
    LocClosedFm (pn 1) (pv σ) →ₕ
    fIsF c (andP (allP (impP (pv fs) (pv ρ))) (allP (impP (pv sn) (pv σ)))) →ₕ
    LocClosedFm (pn 1) (pv c)) 0 := by
  t_simp; ha_intros; ha_split
  lc_close

set_option maxHeartbeats 4000000 in
theorem lc_nilCode : [] ⊢ₕ (∀ₕ cl ρ c,
    LocClosedFm (pn 1) (pv cl) →ₕ LocClosedFm (pn 1) (pv ρ) →ₕ fIsF c (impP (pv cl) (pv ρ)) →ₕ
    LocClosedFm (pn 1) (pv c)) 0 := by
  t_simp; ha_intros; ha_split
  lc_close

set_option maxHeartbeats 4000000 in
theorem lc_fcCode : [] ⊢ₕ (∀ₕ cl ρ sb φ c,
    LocClosedFm (pn 1) (pv cl) →ₕ LocClosedFm (pn 1) (pv ρ) →ₕ LocClosedFm (pn 3) (pv sb) →ₕ
    LocClosedFm (pn 1) (pv φ) →ₕ
    fIsF c (allP (impP (pv cl) (impP (pv ρ) (allP (impP (pv sb) (pv φ)))))) →ₕ
    LocClosedFm (pn 1) (pv c)) 0 := by
  t_simp; ha_intros; ha_split
  lc_close

set_option maxHeartbeats 4000000 in
theorem redCode_lc_b : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh,
    KIs K n ap fs sn cl sb wh →ₕ KLC n ap fs sn cl sb wh →ₕ
    ∀ₕ A ρ, RedCode (pv K) (pv A) (pv ρ) →ₕ LocClosedFm (pn 1) (pv ρ)) 0 := by
  t_simp
  iterate 8 (apply Proves.allI; try ha_simp)
  apply Proves.impI; try ha_simp
  apply Proves.impI; try ha_simp
  ha_split
  t_ind2
  t_apply invRC_rc
  ha_split
  · ha_auto
  · t_apply sz_arr; ha_split
    t_back lc_arrCode
    all_goals ha_back_any
  · -- (`ρ`'s code also has tag 2, so chain rather than `t_apply`)
    t_have sz_prod; ha_chain
    t_back lc_prodCode
    all_goals ha_back_any

/-- The codes of `Red_A` are locally closed at level 1. -/
theorem redCode_lc : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh A ρ,
    KIs K n ap fs sn cl sb wh →ₕ KLC n ap fs sn cl sb wh →ₕ RedCode (pv K) (pv A) (pv ρ) →ₕ
    LocClosedFm (pn 1) (pv ρ)) 0 := by
  t_simp; ha_intros; ha_split
  t_have redCode_lc_b; ha_chain; ha_auto

set_option maxHeartbeats 4000000 in
theorem fundCode_lc_b : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh,
    KIs K n ap fs sn cl sb wh →ₕ KLC n ap fs sn cl sb wh →ₕ
    ∀ₕ G C φ, FundCode (pv K) (pv G) (pv C) (pv φ) →ₕ LocClosedFm (pn 1) (pv φ)) 0 := by
  t_simp
  iterate 8 (apply Proves.allI; try ha_simp)
  apply Proves.impI; try ha_simp
  apply Proves.impI; try ha_simp
  ha_split
  t_ind3
  t_apply invRC_fc
  ha_split
  · t_back lc_nilCode
    all_goals first | (t_back redCode_lc; done) | ha_back_any
  · t_apply sz_cns
    t_back lc_fcCode
    all_goals first | (t_back redCode_lc; done) | ha_back_any

/-- The codes of the fundamental-lemma formulas are locally closed at level 1. -/
theorem fundCode_lc : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh G C φ,
    KIs K n ap fs sn cl sb wh →ₕ KLC n ap fs sn cl sb wh →ₕ FundCode (pv K) (pv G) (pv C) (pv φ) →ₕ
    LocClosedFm (pn 1) (pv φ)) 0 := by
  t_simp; ha_intros; ha_split
  t_have fundCode_lc_b; ha_chain; ha_auto

end PC

