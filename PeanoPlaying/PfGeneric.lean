import PeanoPlaying.PfLC
import PeanoPlaying.HABack

/-!
# Generic facts about opening, inside HA

* `ot_lc`, `of_lc`: opening a locally closed code at or above its bound is
  the identity.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

macro "g_simp" : tactic => `(tactic| first | (pf_simp; try lc_simp) | lc_simp)

/-- Use a closed lemma once, forward. -/
macro "g_apply " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  g_simp
  ha_fwd_head))

/-- Use a closed lemma backward. -/
macro "g_back " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  g_simp
  ha_back_head))

/-- Add a closed lemma to the context. -/
macro "g_have " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  g_simp))

/-! ## Order helpers -/

theorem lt_bvd : [] ⊢ₕ (∀ₕ j k d, j <ₕ k →ₕ k <ₕ tS d →ₕ j <ₕ d) 0 := by
  g_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 1) ?_; ha_simp
  refine Proves.exE (#h 1) ?_; ha_simp
  -- `b, a` are `0, 1`: `j + S a = k`, `k + S b = S d`
  refine Proves.exI (t := add (var 1) (var 0)) ?_; ha_simp
  exact Proves.succ_inj (by ha_ring)

theorem lt_ss : [] ⊢ₕ (∀ₕ a b, a <ₕ b →ₕ tS a <ₕ tS b) 0 := by
  g_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  ha_ring

theorem lt_ss' : [] ⊢ₕ (∀ₕ a b, a <ₕ tS b →ₕ tS a <ₕ tS (tS b)) 0 := by
  g_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  ha_ring

theorem lt_ofNil_snd : [] ⊢ₕ (∀ₕ t p c, fPF (tS t) p c →ₕ p <ₕ c) 0 := by
  g_simp; ha_intros
  exact Proves.pair_lt_snd (#h 0)

theorem lt_ofNil_inner : [] ⊢ₕ (∀ₕ t p c x y,
    fPF (tS t) p c →ₕ fPF x y p →ₕ x <ₕ c ∧ₕ y <ₕ c) 0 := by
  g_simp; ha_intros
  exact .andI (Proves.pair_lt_inner (#h 1) (#h 0)).1 (Proves.pair_lt_inner (#h 1) (#h 0)).2

/-! ## Opening a locally closed code -/

macro "g_ind" : tactic => `(tactic| (
  apply Proves.allI; ha_simp
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
  ha_intros; ha_split))

set_option maxHeartbeats 0 in
theorem ot_lc : [] ⊢ₕ (∀ₕ u t k d,
    LocClosedTm (pv k) (pv t) →ₕ k <ₕ tS d →ₕ OpenTm (pv d) (pv t) (pv u) (pv t)) 0 := by
  g_simp
  g_ind
  g_apply invLC_lct
  ha_split
  · g_apply lt_bvd
    g_back I_otBvLt
  · g_back I_otPv
  · g_back I_otZ
  · g_apply lt_ofNil_snd
    ha_chain
    g_back I_otS
  · g_apply lt_ofNil_inner; ha_split
    ha_chain
    g_back I_otA
  · g_apply lt_ofNil_inner; ha_split
    ha_chain
    g_back I_otM

set_option maxHeartbeats 0 in
theorem of_lc : [] ⊢ₕ (∀ₕ u φ k d,
    LocClosedFm (pv k) (pv φ) →ₕ k <ₕ tS d →ₕ OpenFm (pv d) (pv φ) (pv u) (pv φ)) 0 := by
  g_simp
  g_ind
  g_apply invLC_lcf
  ha_split
  · g_back I_ofEq
    all_goals g_back ot_lc
  · g_back I_ofBot
  all_goals first
    | (g_have lt_ofNil_inner
       ha_chain
       first | g_back I_ofAnd | g_back I_ofOr | g_back I_ofImp)
    | (g_apply lt_ss'
       g_have lt_ofNil_snd
       ha_chain
       first | g_back I_ofEx | g_back I_ofAll)

/-! ## Opening is total on well-formed codes -/

set_option maxHeartbeats 0 in
theorem otBv_tot : [] ⊢ₕ (∀ₕ d j u c,
    fIsF c (bvP (pv j)) →ₕ ∃ₕ o, OpenTm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  -- `p, c, u, j, d` are `0, …, 4`
  have tr := (trichotomy.inst1 (var 3)).inst1 (var 4)
  ha_simp at tr
  refine HA.Proves.cut tr.ofNil ?_; clear tr; ha_split
  · g_back I_otBvLt
  · g_back I_otBvEq
  · g_back I_otBvGt

set_option maxHeartbeats 0 in
theorem ot_tot : [] ⊢ₕ (∀ₕ u d t k,
    LocClosedTm (pv k) (pv t) →ₕ ∃ₕ o, OpenTm (pv d) (pv t) (pv u) (pv o)) 0 := by
  g_simp
  apply Proves.allI; ha_simp
  g_ind
  g_apply invLC_lct
  ha_split
  · g_back otBv_tot
  · g_back I_otPv
  · g_back I_otZ
  all_goals
    g_have lt_ofNil_inner
    g_have lt_ofNil_snd
    ha_chain
    first | g_back I_otS | g_back I_otA | g_back I_otM

/-! Totality of opening, one constructor at a time. -/

set_option maxHeartbeats 0 in
theorem of_eq_tot : [] ⊢ₕ (∀ₕ u d w₁ w₂ k c,
    fIsF c (eqP (pv w₁) (pv w₂)) →ₕ LocClosedTm (pv k) (pv w₁) →ₕ LocClosedTm (pv k) (pv w₂) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros
  -- `c, k, w₂, w₁, d, u` are `0, …, 5`
  ha_inst ot_tot at [var 5, var 4]
  g_simp; ha_split
  ha_chain
  g_back I_ofEq

set_option maxHeartbeats 0 in
theorem of_and_tot : [] ⊢ₕ (∀ₕ u d φ ψ c,
    fIsF c (andP (pv φ) (pv ψ)) →ₕ (∃ₕ o, OpenFm (pv d) (pv φ) (pv u) (pv o)) →ₕ
    (∃ₕ o, OpenFm (pv d) (pv ψ) (pv u) (pv o)) →ₕ ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofAnd

set_option maxHeartbeats 0 in
theorem of_or_tot : [] ⊢ₕ (∀ₕ u d φ ψ c,
    fIsF c (orP (pv φ) (pv ψ)) →ₕ (∃ₕ o, OpenFm (pv d) (pv φ) (pv u) (pv o)) →ₕ
    (∃ₕ o, OpenFm (pv d) (pv ψ) (pv u) (pv o)) →ₕ ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofOr

set_option maxHeartbeats 0 in
theorem of_imp_tot : [] ⊢ₕ (∀ₕ u d φ ψ c,
    fIsF c (impP (pv φ) (pv ψ)) →ₕ (∃ₕ o, OpenFm (pv d) (pv φ) (pv u) (pv o)) →ₕ
    (∃ₕ o, OpenFm (pv d) (pv ψ) (pv u) (pv o)) →ₕ ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofImp

set_option maxHeartbeats 0 in
theorem of_ex_tot : [] ⊢ₕ (∀ₕ u d φ c,
    fIsF c (exP (pv φ)) →ₕ (∃ₕ o, OpenFm (ps (pv d)) (pv φ) (pv u) (pv o)) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofEx

set_option maxHeartbeats 0 in
theorem of_all_tot : [] ⊢ₕ (∀ₕ u d φ c,
    fIsF c (allP (pv φ)) →ₕ (∃ₕ o, OpenFm (ps (pv d)) (pv φ) (pv u) (pv o)) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofAll

end PC
