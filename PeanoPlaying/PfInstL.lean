import PeanoPlaying.PfNum

/-!
# Instantiation with local closure

`allE_nl`, `deriv_inst_l`: `deriv_inst`, also giving the local closure of the
instance. Used by the ∃-Horn instance lemmas (`scripts/exhorn.py`), from the
`lift` lemmas on.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

/-! ## Instantiation with local closure -/

set_option maxHeartbeats 4000000 in
theorem allE_nl : [] ⊢ₕ (∀ₕ m G Y Z B σ ts σf, SAllN (pv m) (pv Z) (pv Y) →ₕ Deriv (pv G) (pv Y) →ₕ
    LocClosedFm (pn 0) (pv Y) →ₕ SubFm (pv m) (pv σ) (pv B) (pv Z) →ₕ SClList (pv σ) →ₕ
    SLen (pv ts) (pv m) →ₕ SClList (pv ts) →ₕ SRev (pv ts) (pv σ) (pv σf) →ₕ
    ∃ₕ ψ, SubFm (pn 0) (pv σf) (pv B) (pv ψ) ∧ₕ LocClosedFm (pn 0) (pv ψ) ∧ₕ Deriv (pv G) (pv ψ)) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros; ha_split
    s_apply invSU_an; ha_split
    all_goals try ha_cc
    s_apply invSU_len; ha_split
    all_goals try ha_cc
    s_apply invSU_ra; ha_split
    all_goals try ha_cc
    ha_auto
  · try ha_simp
    ha_intros; ha_split
    s_apply invSU_an; ha_split
    · ha_cc
    s_apply invSU_len; ha_split
    · ha_cc
    s_apply invSU_ra; ha_split
    · ha_cc
    s_apply cll_cons; ha_split
    s_apply allE_step; ha_split
    s_apply an_open0; ha_split
    t_have lcf_inv_all; ha_chain
    s_apply an_lc1; ha_split
    s_apply sing_tot; ha_split
    s_apply of_sf; ha_split
    s_apply sf_cons; ha_split
    s_apply ISU_clCons; ha_split
    ha_fwd; ha_split
    ha_auto

set_option maxHeartbeats 4000000 in
theorem deriv_inst_l : [] ⊢ₕ (∀ₕ G L B k ts σf, SAllN (pv k) (pv B) (pv L) →ₕ Deriv (pv G) (pv L) →ₕ
    LocClosedFm (pn 0) (pv L) →ₕ SLen (pv ts) (pv k) →ₕ SClList (pv ts) →ₕ SRev (pv ts) (pn 0) (pv σf) →ₕ
    ∃ₕ ψ, SubFm (pn 0) (pv σf) (pv B) (pv ψ) ∧ₕ LocClosedFm (pn 0) (pv ψ) ∧ₕ Deriv (pv G) (pv ψ)) 0 := by
  s_simp; ha_intros
  ha_inst an_lc0 at [var 2, var 3, var 4]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (Proves.impE (#h 0) (#h 6)) (#h 4)) ?_
  ha_inst sf_id at [var 3, var 2]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  refine Proves.cut (Proves.ofNil ISU_clNil) ?_; s_simp; try ha_simp
  ha_inst allE_nl at [var 2, var 5, var 4, var 3, var 3, zero, var 1, var 0]
  s_simp; ha_simp
  exact Proves.impE (Proves.impE (Proves.impE (Proves.impE (Proves.impE (Proves.impE (Proves.impE
    (Proves.impE (#h 0) (#h 11)) (#h 10)) (#h 9)) (#h 2)) (#h 1)) (#h 8)) (#h 7)) (#h 6)

end PC
