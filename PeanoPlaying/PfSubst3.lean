import PeanoPlaying.PfSubst2

/-!
# Substitution of codes, inside HA: the commutation lemmas

* `st_cl`: a closed term is unchanged by any substitution.
* `st_id`, `sf_id`: the empty substitution is the identity on locally closed codes.
* `ot_st`, `of_sf`: opening at `d` is substitution at depth `d` by `[u]`.
* `st_cons`, `sf_cons`: substituting `σ` at `d + 1`, then `[u]` at `d`, is
  substituting `u :: σ` at `d`.
* `rt_st`, `rf_sf`: renaming by `ρ`, then substituting `σ`, is substituting `σ ∘ ρ`.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
/-- `SClTm` gives `ClosedTm` (of the proof table). -/
theorem cl_ct : [] ⊢ₕ (∀ₕ t, SClTm (pv t) →ₕ ClosedTm (pv t)) 0 := by
  s_simp
  s_ind 0
  s_apply invSU_cc
  ha_split
  · s_back I_ctPv
  · s_back I_ctZ
  all_goals
    t_have lt_ofNil_inner
    t_have lt_ofNil_snd
    ha_chain
    first | s_back I_ctS | s_back I_ctA | s_back I_ctM
    all_goals ha_back_any

/-! ## Closed terms, the empty substitution -/

set_option maxHeartbeats 4000000 in
theorem st_cl : [] ⊢ₕ (∀ₕ t d σ, SClTm (pv t) →ₕ SubTm (pv d) (pv σ) (pv t) (pv t)) 0 := by
  s_simp
  s_ind 2
  s_apply invSU_cc
  ha_split
  · s_back ISU_stPv
  · s_back ISU_stZ
  all_goals
    t_have lt_ofNil_inner
    t_have lt_ofNil_snd
    ha_chain
    first | s_back ISU_stS | s_back ISU_stA | s_back ISU_stM
    all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem st_id : [] ⊢ₕ (∀ₕ t d, LocClosedTm (pv d) (pv t) →ₕ SubTm (pv d) (pn 0) (pv t) (pv t)) 0 := by
  s_simp
  s_ind 1
  t_apply invLC_lct
  ha_split
  · s_back ISU_stBvLt
  · s_back ISU_stPv
  · s_back ISU_stZ
  all_goals
    t_have lt_ofNil_inner
    t_have lt_ofNil_snd
    ha_chain
    first | s_back ISU_stS | s_back ISU_stA | s_back ISU_stM
    all_goals ha_back_any

set_option maxHeartbeats 4000000 in
theorem sf_id : [] ⊢ₕ (∀ₕ φ d, LocClosedFm (pv d) (pv φ) →ₕ SubFm (pv d) (pn 0) (pv φ) (pv φ)) 0 := by
  s_simp
  s_ind 1
  t_apply invLC_lcf
  ha_split
  · s_back ISU_sfEq
    all_goals s_back st_id
  · s_back ISU_sfBot
  all_goals
    t_have lt_ofNil_inner
    t_have lt_ofNil_snd
    ha_chain
    first | s_back ISU_sfAnd | s_back ISU_sfOr | s_back ISU_sfImp | s_back ISU_sfEx | s_back ISU_sfAll
    all_goals ha_back_any

/-! ## Rules with the same code on both sides, for backward use -/

set_option maxHeartbeats 4000000 in
theorem st2_bvLt : [] ⊢ₕ (∀ₕ d σ p c c', fIsF c (bvP (pv p)) →ₕ fIsF c' (bvP (pv p)) →ₕ p <ₕ d →ₕ
    SubTm (pv d) (pv σ) (pv c) (pv c')) 0 := by
  s_simp; ha_intros
  -- `c', c, p, σ, d` are `0, …, 4`
  ha_inst ISU_stBvLt at [var 4, var 3, var 2, var 1]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (Proves.impE (#h 0) (#h 3)) (#h 1)) ?_
  ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem st2_pv : [] ⊢ₕ (∀ₕ d σ a c c', fIsF c (pvP (pv a)) →ₕ fIsF c' (pvP (pv a)) →ₕ
    SubTm (pv d) (pv σ) (pv c) (pv c')) 0 := by
  s_simp; ha_intros
  -- `c', c, a, σ, d` are `0, …, 4`
  ha_inst ISU_stPv at [var 4, var 3, var 2, var 1]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 2)) ?_
  ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem st2_z : [] ⊢ₕ (∀ₕ d σ c c', fIsF c zP →ₕ fIsF c' zP →ₕ SubTm (pv d) (pv σ) (pv c) (pv c')) 0 := by
  s_simp; ha_intros
  -- `c', c, σ, d` are `0, …, 3`
  ha_inst ISU_stZ at [var 3, var 2, var 1]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 2)) ?_
  ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem sf2_bot : [] ⊢ₕ (∀ₕ d σ c c', fIsF c botP →ₕ fIsF c' botP →ₕ SubFm (pv d) (pv σ) (pv c) (pv c')) 0 := by
  s_simp; ha_intros
  -- `c', c, σ, d` are `0, …, 3`
  ha_inst ISU_sfBot at [var 3, var 2, var 1]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 2)) ?_
  ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem rt2_bvLt : [] ⊢ₕ (∀ₕ d σ p c c', fIsF c (bvP (pv p)) →ₕ fIsF c' (bvP (pv p)) →ₕ p <ₕ d →ₕ
    RenTm (pv d) (pv σ) (pv c) (pv c')) 0 := by
  s_simp; ha_intros
  ha_inst ISU_rtBvLt at [var 4, var 3, var 2, var 1]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (Proves.impE (#h 0) (#h 3)) (#h 1)) ?_
  ha_split; ha_auto

set_option maxHeartbeats 4000000 in
/-- A closed term is its only substitution instance. -/
theorem st_cl_eq : [] ⊢ₕ (∀ₕ t d σ o, SClTm (pv t) →ₕ SubTm (pv d) (pv σ) (pv t) (pv o) →ₕ o =ₕ t) 0 := by
  s_simp; ha_intros
  -- `o, σ, d, t` are `0, …, 3`
  ha_inst st_cl at [var 3, var 2, var 1]
  ha_inst st_fun at [var 2, var 1, var 3, var 0, var 3]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 1) (#h 3)) ?_
  exact Proves.impE (Proves.impE (#h 1) (#h 3)) (#h 0)

/-! ## Opening at the index itself -/

set_option maxHeartbeats 4000000 in
theorem st_bv_eq : [] ⊢ₕ (∀ₕ d l u c, fIsF c (bvP (pv d)) →ₕ fIsF l (cnsP (pv u) (pn 0)) →ₕ
    SubTm (pv d) (pv l) (pv c) (pv u)) 0 := by
  s_simp; ha_intros
  -- `c, u, l, d` are `0, …, 3`
  ha_inst off_refl at [var 3]
  s_simp; ha_simp; ha_split
  s_apply ISU_nthZ; ha_split
  s_back ISU_stBvGe

end PC
