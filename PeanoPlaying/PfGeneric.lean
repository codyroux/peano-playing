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

theorem lt_bvd : [] ⊢ₕ (fAll fun j => fAll fun k => fAll fun d =>
    fImp (fLtH j k) (fImp (fLtH k (tS d)) (fLtH j d))) 0 := by
  g_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 1) ?_; ha_simp
  refine Proves.exE (#h 1) ?_; ha_simp
  -- `b, a` are `0, 1`: `j + S a = k`, `k + S b = S d`
  refine Proves.exI (t := add (var 1) (var 0)) ?_; ha_simp
  exact Proves.succ_inj (by ha_ring)

theorem lt_ss : [] ⊢ₕ (fAll fun a => fAll fun b =>
    fImp (fLtH a b) (fLtH (tS a) (tS b))) 0 := by
  g_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  ha_ring

theorem lt_ss' : [] ⊢ₕ (fAll fun a => fAll fun b =>
    fImp (fLtH a (tS b)) (fLtH (tS a) (tS (tS b)))) 0 := by
  g_simp; ha_intros
  unfold Formula.lt
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  ha_ring

theorem lt_ofNil_snd : [] ⊢ₕ (fAll fun t => fAll fun p => fAll fun c =>
    fImp (fPF (tS t) p c) (fLtH p c)) 0 := by
  g_simp; ha_intros
  exact Proves.pair_lt_snd (#h 0)

theorem lt_ofNil_inner : [] ⊢ₕ (fAll fun t => fAll fun p => fAll fun c => fAll fun x => fAll fun y =>
    fImp (fPF (tS t) p c) (fImp (fPF x y p) (fAnd (fLtH x c) (fLtH y c)))) 0 := by
  g_simp; ha_intros
  exact .andI (Proves.pair_lt_inner (#h 1) (#h 0)).1 (Proves.pair_lt_inner (#h 1) (#h 0)).2

/-! ## Opening a locally closed code -/

macro "g_ind" : tactic => `(tactic| (
  apply Proves.allI; ha_simp
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; ha_simp
  ha_intros; ha_split))

set_option maxHeartbeats 0 in
theorem ot_lc : [] ⊢ₕ (fAll fun u => fAll fun t => fAll fun k => fAll fun d =>
    fImp (LctH (pv k) (pv t)) (fImp (fLtH k (tS d)) (OtH (pv d) (pv t) (pv u) (pv t)))) 0 := by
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
theorem of_lc : [] ⊢ₕ (fAll fun u => fAll fun φ => fAll fun k => fAll fun d =>
    fImp (LcfH (pv k) (pv φ)) (fImp (fLtH k (tS d)) (OfH (pv d) (pv φ) (pv u) (pv φ)))) 0 := by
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
theorem otBv_tot : [] ⊢ₕ (fAll fun d => fAll fun j => fAll fun u => fAll fun c =>
    fImp (fIsF c (bvP (pv j))) (fEx fun o => OtH (pv d) (pv c) (pv u) (pv o))) 0 := by
  g_simp; ha_intros; ha_split
  -- `p, c, u, j, d` are `0, …, 4`
  have tr := (trichotomy.inst1 (var 3)).inst1 (var 4)
  ha_simp at tr
  refine HA.Proves.cut tr.ofNil ?_; clear tr; ha_split
  · g_back I_otBvLt
  · g_back I_otBvEq
  · g_back I_otBvGt

set_option maxHeartbeats 0 in
theorem ot_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun t => fAll fun k =>
    fImp (LctH (pv k) (pv t)) (fEx fun o => OtH (pv d) (pv t) (pv u) (pv o))) 0 := by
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
theorem of_eq_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun w₁ => fAll fun w₂ => fAll fun k =>
    fAll fun c => fImp (fIsF c (eqP (pv w₁) (pv w₂))) (fImp (LctH (pv k) (pv w₁))
      (fImp (LctH (pv k) (pv w₂)) (fEx fun o => OfH (pv d) (pv c) (pv u) (pv o))))) 0 := by
  g_simp; ha_intros
  -- `c, k, w₂, w₁, d, u` are `0, …, 5`
  ha_inst ot_tot at [var 5, var 4]
  g_simp; ha_split
  ha_chain
  g_back I_ofEq

set_option maxHeartbeats 0 in
theorem of_and_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun φ => fAll fun ψ => fAll fun c =>
    fImp (fIsF c (andP (pv φ) (pv ψ))) (fImp (fEx fun o => OfH (pv d) (pv φ) (pv u) (pv o))
      (fImp (fEx fun o => OfH (pv d) (pv ψ) (pv u) (pv o))
        (fEx fun o => OfH (pv d) (pv c) (pv u) (pv o))))) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofAnd

set_option maxHeartbeats 0 in
theorem of_or_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun φ => fAll fun ψ => fAll fun c =>
    fImp (fIsF c (orP (pv φ) (pv ψ))) (fImp (fEx fun o => OfH (pv d) (pv φ) (pv u) (pv o))
      (fImp (fEx fun o => OfH (pv d) (pv ψ) (pv u) (pv o))
        (fEx fun o => OfH (pv d) (pv c) (pv u) (pv o))))) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofOr

set_option maxHeartbeats 0 in
theorem of_imp_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun φ => fAll fun ψ => fAll fun c =>
    fImp (fIsF c (impP (pv φ) (pv ψ))) (fImp (fEx fun o => OfH (pv d) (pv φ) (pv u) (pv o))
      (fImp (fEx fun o => OfH (pv d) (pv ψ) (pv u) (pv o))
        (fEx fun o => OfH (pv d) (pv c) (pv u) (pv o))))) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofImp

set_option maxHeartbeats 0 in
theorem of_ex_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun φ => fAll fun c =>
    fImp (fIsF c (exP (pv φ))) (fImp (fEx fun o => OfH (ps (pv d)) (pv φ) (pv u) (pv o))
      (fEx fun o => OfH (pv d) (pv c) (pv u) (pv o)))) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofEx

set_option maxHeartbeats 0 in
theorem of_all_tot : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun φ => fAll fun c =>
    fImp (fIsF c (allP (pv φ))) (fImp (fEx fun o => OfH (ps (pv d)) (pv φ) (pv u) (pv o))
      (fEx fun o => OfH (pv d) (pv c) (pv u) (pv o)))) 0 := by
  g_simp; ha_intros; ha_split
  g_back I_ofAll

end PC
