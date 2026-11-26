import PeanoPlaying.PfSubst4

/-!
# Instantiating a universal statement at once

`deriv_inst`: from `Deriv G (∀^k B)` and closed terms `ts = [t₁, …, t_k]`
(`t₁` for the outermost quantifier), `Deriv G ψ` for `ψ = B[t_k, …, t₁]`
(simultaneous substitution, `bv 0 ↦ t_k`). Proved by `k` steps of `∀E`, each
turned into a substitution (`of_sf`) and composed with the previous ones
(`sf_cons`).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

/-! ## One `∀E` -/

set_option maxHeartbeats 4000000 in
theorem open_ex : [] ⊢ₕ (∀ₕ u φ, SClTm (pv u) →ₕ LocClosedFm (pn 1) (pv φ) →ₕ
    ∃ₕ o, OpenFm (pn 0) (pv φ) (pv u) (pv o)) 0 := by
  s_simp; ha_intros
  -- `φ, u` are `0, 1`
  ha_inst of_tot at [var 1, var 0, succ zero, zero]
  s_simp; ha_simp
  exact Proves.impE (#h 0) (#h 1)

set_option maxHeartbeats 4000000 in
theorem sing_tot : [] ⊢ₕ (∀ₕ u, SClTm (pv u) →ₕ ∃ₕ l, fIsF l (cnsP (pv u) (pn 0)) ∧ₕ SLen (pv l) (pn 1)) 0 := by
  s_simp; ha_intros
  -- `u` is `0`
  ha_inst cns_tot at [var 0, zero]
  s_simp; ha_simp; ha_split
  s_have ISU_lenZ; ha_split
  s_apply ISU_lenS; ha_split
  ha_auto

set_option maxHeartbeats 4000000 in
theorem allE_step : [] ⊢ₕ (∀ₕ G Y Y1 u, Deriv (pv G) (pv Y) →ₕ fIsF Y (allP (pv Y1)) →ₕ
    LocClosedFm (pn 0) (pv Y) →ₕ SClTm (pv u) →ₕ
    ∃ₕ Y2, OpenFm (pn 0) (pv Y1) (pv u) (pv Y2) ∧ₕ LocClosedFm (pn 0) (pv Y2) ∧ₕ Deriv (pv G) (pv Y2)) 0 := by
  s_simp; ha_intros; ha_split
  s_have cl_ct; ha_chain
  t_have lcf_inv_all; ha_chain
  s_apply open_ex; ha_split
  t_have open_lc; ha_chain
  t_have deriv_allE; ha_chain
  ha_auto

/-! ## Offsets -/

set_option maxHeartbeats 4000000 in
theorem off_zero : [] ⊢ₕ (∀ₕ d e, SOff (pv d) (pv e) (pn 0) →ₕ e =ₕ d) 0 := by
  s_simp; ha_intros
  -- `e, d` are `0, 1`
  ha_inst off_add at [var 1, var 0, zero]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  ha_ring

set_option maxHeartbeats 4000000 in
theorem off_unshift : [] ⊢ₕ (∀ₕ d e j, SOff (pv d) (pv e) (ps (pv j)) →ₕ SOff (ps (pv d)) (pv e) (pv j)) 0 := by
  s_simp; ha_intros
  -- `j, e, d` are `0, 1, 2`
  ha_inst off_add at [var 2, var 1, succ (var 0)]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  ha_inst off_of_add at [succ (var 2), var 0]
  s_simp; ha_simp
  refine Proves.cut (φ := add (succ (var 2)) (var 0) ≐ var 1) (by ha_ring) ?_
  ha_split; ha_auto

/-! ## Under a prefix of universal quantifiers -/

set_option maxHeartbeats 4000000 in
/-- Opening `∀^m Z` at `d` opens `Z` at `d + m`. -/
theorem an_open : [] ⊢ₕ (∀ₕ m d e Z Y u Y', SOff (pv d) (pv e) (pv m) →ₕ SAllN (pv m) (pv Z) (pv Y) →ₕ
    OpenFm (pv d) (pv Y) (pv u) (pv Y') →ₕ
    ∃ₕ Z', SAllN (pv m) (pv Z') (pv Y') ∧ₕ OpenFm (pv e) (pv Z) (pv u) (pv Z')) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros
    -- `Y'` is `0`: it is `Z'`
    refine Proves.exI (t := var 0) ?_; ha_simp
    ha_split
    s_have off_zero; ha_chain
    s_apply invSU_an; ha_split
    · apply Proves.andI
      · s_back ISU_anZ
      · ha_auto
    · ha_cc
  · try ha_simp
    ha_intros; ha_split
    s_apply invSU_an; ha_split
    · ha_cc
    s_apply off_unshift; ha_split
    s_apply ofs_all; ha_split
    ha_fwd; ha_split
    s_apply ISU_anS; ha_split
    ha_auto

set_option maxHeartbeats 4000000 in
theorem an_s : [] ⊢ₕ (∀ₕ m Z Y, SAllN (ps (pv m)) (pv Z) (pv Y) →ₕ
    ∃ₕ c, fIsF Y (allP (pv c)) ∧ₕ SAllN (pv m) (pv Z) (pv c)) 0 := by
  s_simp; ha_intros; ha_split
  s_apply invSU_an; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem an_lc : [] ⊢ₕ (∀ₕ m k e Z Y, SOff (pv k) (pv e) (pv m) →ₕ SAllN (pv m) (pv Z) (pv Y) →ₕ
    LocClosedFm (pv k) (pv Y) →ₕ LocClosedFm (pv e) (pv Z)) 0 := by
  s_simp
  apply Proves.ind
  · try ha_simp
    ha_intros; ha_split
    s_have off_zero; ha_chain
    s_apply invSU_an; ha_split
    · ha_auto
    · ha_cc
  · try ha_simp
    ha_intros
    -- `Y, Z, e, k` are `0, …, 3`; the hypothesis at `S k, e, Z`
    refine Proves.cut (Proves.allE (t := succ (var 3)) (#h 3)) ?_; try ha_simp
    refine Proves.cut (Proves.allE (t := var 2) (#h 0)) (Proves.drop2 ?_); try ha_simp
    refine Proves.cut (Proves.allE (t := var 1) (#h 0)) (Proves.drop2 ?_); try ha_simp
    ha_split
    s_apply an_s; ha_split
    s_apply off_unshift; ha_split
    t_have lcf_inv_all; ha_chain
    ha_auto

set_option maxHeartbeats 4000000 in
theorem an_open0 : [] ⊢ₕ (∀ₕ m Z Y u Y', SAllN (pv m) (pv Z) (pv Y) →ₕ OpenFm (pn 0) (pv Y) (pv u) (pv Y') →ₕ
    ∃ₕ Z', SAllN (pv m) (pv Z') (pv Y') ∧ₕ OpenFm (pv m) (pv Z) (pv u) (pv Z')) 0 := by
  s_simp; ha_intros
  -- `Y', u, Y, Z, m` are `0, …, 4`
  ha_inst ISU_offZ at [var 4]
  s_simp; ha_simp; ha_split
  s_apply an_open; ha_split
  ha_auto

set_option maxHeartbeats 4000000 in
theorem an_lc1 : [] ⊢ₕ (∀ₕ m Z Y, SAllN (pv m) (pv Z) (pv Y) →ₕ LocClosedFm (pn 1) (pv Y) →ₕ
    LocClosedFm (ps (pv m)) (pv Z)) 0 := by
  s_simp; ha_intros
  -- `Y, Z, m` are `0, 1, 2`
  ha_inst ISU_offZ at [var 2]
  ha_inst ISU_offS at [zero, var 2, var 2]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  ha_inst an_lc at [var 2, succ zero, succ (var 2), var 1, var 0]
  s_simp; ha_simp
  exact Proves.impE (Proves.impE (Proves.impE (#h 0) (#h 1)) (#h 5)) (#h 4)

set_option maxHeartbeats 4000000 in
theorem an_lc0 : [] ⊢ₕ (∀ₕ m Z Y, SAllN (pv m) (pv Z) (pv Y) →ₕ LocClosedFm (pn 0) (pv Y) →ₕ
    LocClosedFm (pv m) (pv Z)) 0 := by
  s_simp; ha_intros
  -- `Y, Z, m` are `0, 1, 2`
  ha_inst ISU_offZ at [var 2]
  ha_inst an_lc at [var 2, zero, var 2, var 1, var 0]
  s_simp; ha_simp
  exact Proves.impE (Proves.impE (Proves.impE (#h 0) (#h 1)) (#h 3)) (#h 2)

/-! ## `k` steps of `∀E` -/

set_option maxHeartbeats 4000000 in
/-- `Y = ∀^m Z` is derivable, `Z = B[σ]` at depth `m`: instantiating the `m`
quantifiers by `ts` gives `B[reverse ts ++ σ]`. -/
theorem allE_n : [] ⊢ₕ (∀ₕ m G Y Z B σ ts σf, SAllN (pv m) (pv Z) (pv Y) →ₕ Deriv (pv G) (pv Y) →ₕ
    LocClosedFm (pn 0) (pv Y) →ₕ SubFm (pv m) (pv σ) (pv B) (pv Z) →ₕ SClList (pv σ) →ₕ
    SLen (pv ts) (pv m) →ₕ SClList (pv ts) →ₕ SRev (pv ts) (pv σ) (pv σf) →ₕ
    ∃ₕ ψ, SubFm (pn 0) (pv σf) (pv B) (pv ψ) ∧ₕ Deriv (pv G) (pv ψ)) 0 := by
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
    -- one `∀E`
    s_apply allE_step; ha_split
    s_apply an_open0; ha_split
    t_have lcf_inv_all; ha_chain
    s_apply an_lc1; ha_split
    -- it is a substitution, composed with `σ`
    s_apply sing_tot; ha_split
    s_apply of_sf; ha_split
    s_apply sf_cons; ha_split
    s_apply ISU_clCons; ha_split
    ha_fwd; ha_split
    ha_auto

set_option maxHeartbeats 4000000 in
/-- **Instantiation.** From `Deriv G L`, `L = ∀^k B` closed, and closed terms
`ts` (`k` of them, the outermost quantifier's first): `Deriv G ψ` for
`ψ = B[σf]`, `σf = reverse ts` (so `bv 0` is the last term). -/
theorem deriv_inst : [] ⊢ₕ (∀ₕ G L B k ts σf, SAllN (pv k) (pv B) (pv L) →ₕ Deriv (pv G) (pv L) →ₕ
    LocClosedFm (pn 0) (pv L) →ₕ SLen (pv ts) (pv k) →ₕ SClList (pv ts) →ₕ SRev (pv ts) (pn 0) (pv σf) →ₕ
    ∃ₕ ψ, SubFm (pn 0) (pv σf) (pv B) (pv ψ) ∧ₕ Deriv (pv G) (pv ψ)) 0 := by
  s_simp; ha_intros
  -- `σf, ts, k, B, L, G` are `0, …, 5`
  ha_inst an_lc0 at [var 2, var 3, var 4]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (Proves.impE (#h 0) (#h 6)) (#h 4)) ?_
  ha_inst sf_id at [var 3, var 2]
  s_simp; ha_simp
  refine Proves.cut (Proves.impE (#h 0) (#h 1)) ?_
  refine Proves.cut (Proves.ofNil ISU_clNil) ?_; s_simp; try ha_simp
  ha_inst allE_n at [var 2, var 5, var 4, var 3, var 3, zero, var 1, var 0]
  s_simp; ha_simp
  exact Proves.impE (Proves.impE (Proves.impE (Proves.impE (Proves.impE (Proves.impE (Proves.impE
    (Proves.impE (#h 0) (#h 11)) (#h 10)) (#h 9)) (#h 2)) (#h 1)) (#h 8)) (#h 7)) (#h 6)

end PC
