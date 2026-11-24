import PeanoPlaying.PfGeneric

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

theorem sz_and : [] ⊢ₕ (fAll fun c => fAll fun φ => fAll fun ψ =>
    fImp (fIsF c (andP (pv φ) (pv ψ))) (fAnd (fLtH φ c) (fLtH ψ c))) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_or : [] ⊢ₕ (fAll fun c => fAll fun φ => fAll fun ψ =>
    fImp (fIsF c (orP (pv φ) (pv ψ))) (fAnd (fLtH φ c) (fLtH ψ c))) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_imp : [] ⊢ₕ (fAll fun c => fAll fun φ => fAll fun ψ =>
    fImp (fIsF c (impP (pv φ) (pv ψ))) (fAnd (fLtH φ c) (fLtH ψ c))) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_ex : [] ⊢ₕ (fAll fun c => fAll fun φ =>
    fImp (fIsF c (exP (pv φ))) (fLtH φ c)) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_snd; ha_auto

theorem sz_all : [] ⊢ₕ (fAll fun c => fAll fun φ =>
    fImp (fIsF c (allP (pv φ))) (fLtH φ c)) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_snd; ha_auto

set_option maxHeartbeats 0 in
theorem of_tot_b : [] ⊢ₕ (fAll fun u => fAll fun n => fAll fun φ => fAll fun k => fAll fun d =>
    fImp (fLtH φ n) (fImp (LcfH (pv k) (pv φ)) (fEx fun o => OfH (pv d) (pv φ) (pv u) (pv o)))) 0 := by
  g_simp
  apply Proves.allI; ha_simp
  apply Proves.ind
  · try ha_simp
    ha_intros
    refine HA.Proves.cut (HA.Proves.ofNil not_lt_zero) ?_
    try ha_simp
    ha_fwd_head
    ha_split
  · try ha_simp
    ha_intros; ha_split
    g_apply invLC_lcf
    ha_split
    · g_back of_eq_tot
    · g_back I_ofBot
    · g_have sz_and; ha_chain; g_have lt_bvd; ha_chain
      g_back of_and_tot
      all_goals ha_back_any
    · g_have sz_or; ha_chain; g_have lt_bvd; ha_chain
      g_back of_or_tot
      all_goals ha_back_any
    · g_have sz_imp; ha_chain; g_have lt_bvd; ha_chain
      g_back of_imp_tot
      all_goals ha_back_any
    · g_have sz_ex; ha_chain; g_have lt_bvd; ha_chain
      g_back of_ex_tot
      all_goals ha_back_any
    · g_have sz_all; ha_chain; g_have lt_bvd; ha_chain
      g_back of_all_tot
      all_goals ha_back_any

set_option maxHeartbeats 0 in
theorem of_tot : [] ⊢ₕ (fAll fun u => fAll fun φ => fAll fun k => fAll fun d =>
    fImp (LcfH (pv k) (pv φ)) (fEx fun o => OfH (pv d) (pv φ) (pv u) (pv o))) 0 := by
  g_simp; ha_intros
  -- `d, k, φ, u` are `0, 1, 2, 3`
  ha_inst of_tot_b at [var 3, succ (var 2), var 2, var 1, var 0]
  ha_inst lt_succ_self at [var 2]
  g_simp
  exact Proves.impE (Proves.impE (#h 1) (#h 0)) (#h 2)

end PC
