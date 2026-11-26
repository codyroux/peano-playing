import PeanoPlaying.PfGeneric

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

theorem sz_and : [] ⊢ₕ (∀ₕ c φ ψ, fIsF c (andP (pv φ) (pv ψ)) →ₕ φ <ₕ c ∧ₕ ψ <ₕ c) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_or : [] ⊢ₕ (∀ₕ c φ ψ, fIsF c (orP (pv φ) (pv ψ)) →ₕ φ <ₕ c ∧ₕ ψ <ₕ c) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_imp : [] ⊢ₕ (∀ₕ c φ ψ, fIsF c (impP (pv φ) (pv ψ)) →ₕ φ <ₕ c ∧ₕ ψ <ₕ c) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_inner; ha_split; ha_auto

theorem sz_ex : [] ⊢ₕ (∀ₕ c φ, fIsF c (exP (pv φ)) →ₕ φ <ₕ c) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_snd; ha_auto

theorem sz_all : [] ⊢ₕ (∀ₕ c φ, fIsF c (allP (pv φ)) →ₕ φ <ₕ c) 0 := by
  g_simp; ha_intros; ha_split
  g_apply lt_ofNil_snd; ha_auto

/-! Induction step of `of_tot_b`, one constructor per lemma (keeps memory low). -/

set_option maxHeartbeats 4000000 in
theorem of_and_step : [] ⊢ₕ (∀ₕ u n k d c φ ψ,
    (∀ₕ φ' k' d', φ' <ₕ n →ₕ LocClosedFm (pv k') (pv φ') →ₕ ∃ₕ o, OpenFm (pv d') (pv φ') (pv u) (pv o)) →ₕ
    c <ₕ tS n →ₕ fIsF c (andP (pv φ) (pv ψ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ LocClosedFm (pv k) (pv ψ) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_have sz_and; ha_chain; g_have lt_bvd; ha_chain
  g_back of_and_tot
  all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem of_or_step : [] ⊢ₕ (∀ₕ u n k d c φ ψ,
    (∀ₕ φ' k' d', φ' <ₕ n →ₕ LocClosedFm (pv k') (pv φ') →ₕ ∃ₕ o, OpenFm (pv d') (pv φ') (pv u) (pv o)) →ₕ
    c <ₕ tS n →ₕ fIsF c (orP (pv φ) (pv ψ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ LocClosedFm (pv k) (pv ψ) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_have sz_or; ha_chain; g_have lt_bvd; ha_chain
  g_back of_or_tot
  all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem of_imp_step : [] ⊢ₕ (∀ₕ u n k d c φ ψ,
    (∀ₕ φ' k' d', φ' <ₕ n →ₕ LocClosedFm (pv k') (pv φ') →ₕ ∃ₕ o, OpenFm (pv d') (pv φ') (pv u) (pv o)) →ₕ
    c <ₕ tS n →ₕ fIsF c (impP (pv φ) (pv ψ)) →ₕ LocClosedFm (pv k) (pv φ) →ₕ LocClosedFm (pv k) (pv ψ) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_have sz_imp; ha_chain; g_have lt_bvd; ha_chain
  g_back of_imp_tot
  all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem of_ex_step : [] ⊢ₕ (∀ₕ u n k d c φ,
    (∀ₕ φ' k' d', φ' <ₕ n →ₕ LocClosedFm (pv k') (pv φ') →ₕ ∃ₕ o, OpenFm (pv d') (pv φ') (pv u) (pv o)) →ₕ
    c <ₕ tS n →ₕ fIsF c (exP (pv φ)) →ₕ LocClosedFm (ps (pv k)) (pv φ) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_have sz_ex; ha_chain; g_have lt_bvd; ha_chain
  g_back of_ex_tot
  all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem of_all_step : [] ⊢ₕ (∀ₕ u n k d c φ,
    (∀ₕ φ' k' d', φ' <ₕ n →ₕ LocClosedFm (pv k') (pv φ') →ₕ ∃ₕ o, OpenFm (pv d') (pv φ') (pv u) (pv o)) →ₕ
    c <ₕ tS n →ₕ fIsF c (allP (pv φ)) →ₕ LocClosedFm (ps (pv k)) (pv φ) →ₕ
    ∃ₕ o, OpenFm (pv d) (pv c) (pv u) (pv o)) 0 := by
  g_simp; ha_intros; ha_split
  g_have sz_all; ha_chain; g_have lt_bvd; ha_chain
  g_back of_all_tot
  all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem of_tot_b : [] ⊢ₕ (∀ₕ u n φ k d,
    φ <ₕ n →ₕ LocClosedFm (pv k) (pv φ) →ₕ ∃ₕ o, OpenFm (pv d) (pv φ) (pv u) (pv o)) 0 := by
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
    · g_back of_and_step
    · g_back of_or_step
    · g_back of_imp_step
    · g_back of_ex_step
    · g_back of_all_step

set_option maxHeartbeats 4000000 in
theorem of_tot : [] ⊢ₕ (∀ₕ u φ k d,
    LocClosedFm (pv k) (pv φ) →ₕ ∃ₕ o, OpenFm (pv d) (pv φ) (pv u) (pv o)) 0 := by
  g_simp; ha_intros
  -- `d, k, φ, u` are `0, 1, 2, 3`
  ha_inst of_tot_b at [var 3, succ (var 2), var 2, var 1, var 0]
  ha_inst lt_succ_self at [var 2]
  -- `ha_simp` pushes the substitutions through; otherwise `exact` unfolds `JustPf` by `whnf`
  g_simp; ha_simp
  exact Proves.impE (Proves.impE (#h 1) (#h 0)) (#h 2)

end PC
