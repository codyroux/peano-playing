import PeanoPlaying.PfFun

/-!
# Derived rules of the coded proof system

Generic in the context `G`: weakening from the empty context, and the rules
used to build the Tait proofs.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

open Lean Elab Tactic in
/-- Print the formula of each goal, without the context (debugging). -/
elab "ha_goals" : tactic => do
  for g in ← getGoals do
    let t ← instantiateMVars (← g.getType)
    logInfo m!"⊢ {t.appArg!}"

set_option maxHeartbeats 4000000 in
/-- Weakening from the empty context: every number is a context (`0` or `S⟨φ, G⟩`). -/
theorem weak0 : [] ⊢ₕ (∀ₕ G φ, Deriv (pn 0) (pv φ) →ₕ Deriv (pv G) (pv φ)) 0 := by
  t_simp
  t_ind2
  -- `φ, G` are `2, 3`
  ha_inst zero_or_succ at [var 3]; ha_simp; ha_split
  · ha_auto
  · -- `G = S p`, `p = ⟨ψ, G'⟩`: weaken from `G' < G`
    ha_inst pair_surj at [var 0]; ha_simp; ha_split
    t_have sz_cns; ha_chain
    t_back I_weak

/-! ## Computing openings bottom-up

`mo_*`: the opening of a compound code, from the openings of its parts
(forward: every variable is fixed by a premise). `of_id*`: a code locally
closed at `k` is unchanged by opening at `d ≥ k`. -/

set_option maxHeartbeats 4000000 in
theorem mo_and : [] ⊢ₕ (∀ₕ d u c α β α' β',
    fIsF c (andP (pv α) (pv β)) →ₕ OpenFm (pv d) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv β) (pv u) (pv β') →ₕ
    ∃ₕ c', fIsF c' (andP (pv α') (pv β')) ∧ₕ OpenFm (pv d) (pv c) (pv u) (pv c')) 0 := by
  t_simp; ha_intros; ha_split
  ha_newpair; ha_split
  -- the code `⟨2, ·⟩`
  refine Proves.cut (Proves.pair_ex (succ (succ zero)) (var 0)) ?_
  apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · t_back I_ofAnd

set_option maxHeartbeats 4000000 in
theorem mo_or : [] ⊢ₕ (∀ₕ d u c α β α' β',
    fIsF c (orP (pv α) (pv β)) →ₕ OpenFm (pv d) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv β) (pv u) (pv β') →ₕ
    ∃ₕ c', fIsF c' (orP (pv α') (pv β')) ∧ₕ OpenFm (pv d) (pv c) (pv u) (pv c')) 0 := by
  t_simp; ha_intros; ha_split
  ha_newpair; ha_split
  -- the code `⟨3, ·⟩`
  refine Proves.cut (Proves.pair_ex (succ (succ (succ zero))) (var 0)) ?_
  apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · t_back I_ofOr

set_option maxHeartbeats 4000000 in
theorem mo_imp : [] ⊢ₕ (∀ₕ d u c α β α' β',
    fIsF c (impP (pv α) (pv β)) →ₕ OpenFm (pv d) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv β) (pv u) (pv β') →ₕ
    ∃ₕ c', fIsF c' (impP (pv α') (pv β')) ∧ₕ OpenFm (pv d) (pv c) (pv u) (pv c')) 0 := by
  t_simp; ha_intros; ha_split
  ha_newpair; ha_split
  -- the code `⟨4, ·⟩`
  refine Proves.cut (Proves.pair_ex (succ (succ (succ (succ zero)))) (var 0)) ?_
  apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · t_back I_ofImp

set_option maxHeartbeats 4000000 in
theorem mo_ex : [] ⊢ₕ (∀ₕ d u c α α',
    fIsF c (exP (pv α)) →ₕ OpenFm (ps (pv d)) (pv α) (pv u) (pv α') →ₕ
    ∃ₕ c', fIsF c' (exP (pv α')) ∧ₕ OpenFm (pv d) (pv c) (pv u) (pv c')) 0 := by
  t_simp; ha_intros; ha_split
  ha_newpair; ha_split
  refine Proves.exI (t := var 0) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · t_back I_ofEx

set_option maxHeartbeats 4000000 in
theorem mo_all : [] ⊢ₕ (∀ₕ d u c α α',
    fIsF c (allP (pv α)) →ₕ OpenFm (ps (pv d)) (pv α) (pv u) (pv α') →ₕ
    ∃ₕ c', fIsF c' (allP (pv α')) ∧ₕ OpenFm (pv d) (pv c) (pv u) (pv c')) 0 := by
  t_simp; ha_intros; ha_split
  ha_newpair; ha_split
  refine Proves.exI (t := var 0) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · t_back I_ofAll

set_option maxHeartbeats 4000000 in
theorem of_id11 : [] ⊢ₕ (∀ₕ u φ,
    LocClosedFm (pn 1) (pv φ) →ₕ ClosedTm (pv u) →ₕ OpenFm (pn 1) (pv φ) (pv u) (pv φ)) 0 := by
  t_simp; ha_intros
  ha_inst lt_succ_self at [succ zero]
  try ha_simp
  ha_split
  t_back of_lc

set_option maxHeartbeats 4000000 in
theorem of_id12 : [] ⊢ₕ (∀ₕ u φ,
    LocClosedFm (pn 1) (pv φ) →ₕ ClosedTm (pv u) →ₕ OpenFm (pn 2) (pv φ) (pv u) (pv φ)) 0 := by
  t_simp; ha_intros
  ha_inst lt_succ_self at [succ zero]
  ha_inst lt_succ_self at [succ (succ zero)]
  t_have' lt_trans; ha_chain
  try ha_simp
  ha_split
  t_back of_lc

set_option maxHeartbeats 4000000 in
theorem of_id22 : [] ⊢ₕ (∀ₕ u φ,
    LocClosedFm (pn 2) (pv φ) →ₕ ClosedTm (pv u) →ₕ OpenFm (pn 2) (pv φ) (pv u) (pv φ)) 0 := by
  t_simp; ha_intros
  ha_inst lt_succ_self at [succ (succ zero)]
  try ha_simp
  ha_split
  t_back of_lc

set_option maxHeartbeats 4000000 in
theorem of_id13 : [] ⊢ₕ (∀ₕ u φ,
    LocClosedFm (pn 1) (pv φ) →ₕ ClosedTm (pv u) →ₕ OpenFm (pn 3) (pv φ) (pv u) (pv φ)) 0 := by
  t_simp; ha_intros
  ha_inst lt_succ_self at [succ zero]
  ha_inst lt_succ_self at [succ (succ zero)]
  ha_inst lt_succ_self at [succ (succ (succ zero))]
  t_have' lt_trans; ha_chain
  try ha_simp
  ha_split
  t_back of_lc

set_option maxHeartbeats 4000000 in
theorem of_id23 : [] ⊢ₕ (∀ₕ u φ,
    LocClosedFm (pn 2) (pv φ) →ₕ ClosedTm (pv u) →ₕ OpenFm (pn 3) (pv φ) (pv u) (pv φ)) 0 := by
  t_simp; ha_intros
  ha_inst lt_succ_self at [succ (succ zero)]
  ha_inst lt_succ_self at [succ (succ (succ zero))]
  t_have' lt_trans; ha_chain
  try ha_simp
  ha_split
  t_back of_lc

set_option maxHeartbeats 4000000 in
theorem of_id33 : [] ⊢ₕ (∀ₕ u φ,
    LocClosedFm (pn 3) (pv φ) →ₕ ClosedTm (pv u) →ₕ OpenFm (pn 3) (pv φ) (pv u) (pv φ)) 0 := by
  t_simp; ha_intros
  ha_inst lt_succ_self at [succ (succ (succ zero))]
  try ha_simp
  ha_split
  t_back of_lc

/-! ## Weak-head expansion at `nat` -/

set_option maxHeartbeats 4000000 in
/-- `Red_nat` is closed under weak-head expansion, as a derived rule, from the
object lemma `∀z. (∃r. z ⟶wh r ∧ Red_nat(r)) ⊃ Red_nat(z)` (code `c`). -/
theorem rx_nat : [] ⊢ₕ (∀ₕ G n wh c t r wt wtr nt nr,
    LocClosedFm (pn 1) (pv n) →ₕ LocClosedFm (pn 2) (pv wh) →ₕ
    fIsF c (allP (impP (exP (andP (pv wh) (pv n))) (pv n))) →ₕ Deriv (pv G) (pv c) →ₕ
    ClosedTm (pv t) →ₕ ClosedTm (pv r) →ₕ
    OpenFm (pn 1) (pv wh) (pv t) (pv wt) →ₕ OpenFm (pn 0) (pv wt) (pv r) (pv wtr) →ₕ
    OpenFm (pn 0) (pv n) (pv t) (pv nt) →ₕ OpenFm (pn 0) (pv n) (pv r) (pv nr) →ₕ
    Deriv (pv G) (pv wtr) →ₕ Deriv (pv G) (pv nr) →ₕ Deriv (pv G) (pv nt)) 0 := by
  t_simp; ha_intros; ha_split
  -- `c = ∀B`, `B = X ⊃ n`, `X = ∃Z`, `Z = wh ∧ n`; open `B` at `t`
  t_have of_id11; ha_chain
  t_apply mo_and; ha_split
  t_apply mo_ex; ha_split
  t_apply mo_imp; ha_split
  -- `∀E` at `t`; then `Zr = wtr ∧ nr` from `Zt = wt ∧ n`, and `∃I`, `⊃E`
  t_back I_impE
  · t_back deriv_allE
  · -- `∃I` at `r`, with `Zr = wtr ∧ nr`
    t_apply mo_and; ha_split
    t_apply I_ocI; ha_split
    t_apply I_andI; ha_split
    t_back I_exI

end PC
