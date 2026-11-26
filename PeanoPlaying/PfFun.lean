import PeanoPlaying.PfTaitBasic

/-!
# Opening is a function, inside HA

* `ots_*`, `ofs_*`: opening, inverted by the shape of the code that is opened.
* `ot_fun`, `of_fun`: two openings of the same code at the same index by the
  same term agree. (Each case inverts one opening, then the other by shape:
  inverting both at once is a 49-way product.)
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

/-- Refute `x < x`, `x < y < x`. -/
macro "lt_clash" : tactic => `(tactic| (
  t_have' lt_irrefl
  t_have' lt_trans
  ha_chain))

/-! ## Opening by the shape of the code -/

set_option maxHeartbeats 4000000 in
theorem ots_bv : [] ⊢ₕ (∀ₕ d t u o j,
    fIsF t (bvP (pv j)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ
    (j <ₕ d ∧ₕ fIsF o (bvP (pv j))) ∨ₕ (d <ₕ j ∧ₕ fIsF o (bvP (pv j))) ∨ₕ (j =ₕ d ∧ₕ o =ₕ u)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_ot; ha_split
  all_goals first
    | ha_cc
    | (apply Proves.orI₁; ha_auto; done)
    | (apply Proves.orI₂; apply Proves.orI₁; ha_auto; done)
    | (apply Proves.orI₂; apply Proves.orI₂; ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ots_pv : [] ⊢ₕ (∀ₕ d t u o a,
    fIsF t (pvP (pv a)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ fIsF o (pvP (pv a))) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_ot; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ots_z : [] ⊢ₕ (∀ₕ d t u o,
    fIsF t zP →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ fIsF o zP) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_ot; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ots_s : [] ⊢ₕ (∀ₕ d t u o w,
    fIsF t (sP (pv w)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ
    ∃ₕ r, fIsF o (sP (pv r)) ∧ₕ OpenTm (pv d) (pv w) (pv u) (pv r)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_ot; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ots_a : [] ⊢ₕ (∀ₕ d t u o w v,
    fIsF t (aP (pv w) (pv v)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ
    ∃ₕ r s, fIsF o (aP (pv r) (pv s)) ∧ₕ OpenTm (pv d) (pv w) (pv u) (pv r) ∧ₕ
      OpenTm (pv d) (pv v) (pv u) (pv s)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_ot; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ots_m : [] ⊢ₕ (∀ₕ d t u o w v,
    fIsF t (mP (pv w) (pv v)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ
    ∃ₕ r s, fIsF o (mP (pv r) (pv s)) ∧ₕ OpenTm (pv d) (pv w) (pv u) (pv r) ∧ₕ
      OpenTm (pv d) (pv v) (pv u) (pv s)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_ot; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_eq : [] ⊢ₕ (∀ₕ d φ u o w v,
    fIsF φ (eqP (pv w) (pv v)) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    ∃ₕ r s, fIsF o (eqP (pv r) (pv s)) ∧ₕ OpenTm (pv d) (pv w) (pv u) (pv r) ∧ₕ
      OpenTm (pv d) (pv v) (pv u) (pv s)) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_bot : [] ⊢ₕ (∀ₕ d φ u o,
    fIsF φ botP →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ fIsF o botP) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_and : [] ⊢ₕ (∀ₕ d φ u o α β,
    fIsF φ (andP (pv α) (pv β)) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    ∃ₕ α' β', fIsF o (andP (pv α') (pv β')) ∧ₕ OpenFm (pv d) (pv α) (pv u) (pv α') ∧ₕ
      OpenFm (pv d) (pv β) (pv u) (pv β')) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_or : [] ⊢ₕ (∀ₕ d φ u o α β,
    fIsF φ (orP (pv α) (pv β)) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    ∃ₕ α' β', fIsF o (orP (pv α') (pv β')) ∧ₕ OpenFm (pv d) (pv α) (pv u) (pv α') ∧ₕ
      OpenFm (pv d) (pv β) (pv u) (pv β')) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_imp : [] ⊢ₕ (∀ₕ d φ u o α β,
    fIsF φ (impP (pv α) (pv β)) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    ∃ₕ α' β', fIsF o (impP (pv α') (pv β')) ∧ₕ OpenFm (pv d) (pv α) (pv u) (pv α') ∧ₕ
      OpenFm (pv d) (pv β) (pv u) (pv β')) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_ex : [] ⊢ₕ (∀ₕ d φ u o α,
    fIsF φ (exP (pv α)) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    ∃ₕ α', fIsF o (exP (pv α')) ∧ₕ OpenFm (ps (pv d)) (pv α) (pv u) (pv α')) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

set_option maxHeartbeats 4000000 in
theorem ofs_all : [] ⊢ₕ (∀ₕ d φ u o α,
    fIsF φ (allP (pv α)) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    ∃ₕ α', fIsF o (allP (pv α')) ∧ₕ OpenFm (ps (pv d)) (pv α) (pv u) (pv α')) 0 := by
  t_simp; ha_intros; ha_split
  t_apply inv_of; ha_split
  all_goals first | ha_cc | (ha_auto; done)

/-! ## Functionality

Induction on a size bound `n`. The main proof inverts one opening (`o`); each
case lemma takes that inversion and the other opening (`o'`), inverts it by
shape (`t_apply`: one instance) and uses the induction hypothesis. -/

set_option maxHeartbeats 4000000 in
theorem otf_bvLt : [] ⊢ₕ (∀ₕ d u t o o' j,
    fIsF t (bvP (pv j)) →ₕ j <ₕ d →ₕ fIsF o (bvP (pv j)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_apply ots_bv; ha_split
  all_goals first | ha_cc | lt_clash

set_option maxHeartbeats 4000000 in
theorem otf_bvGt : [] ⊢ₕ (∀ₕ d u t o o' j,
    fIsF t (bvP (pv j)) →ₕ d <ₕ j →ₕ fIsF o (bvP (pv j)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_apply ots_bv; ha_split
  all_goals first | ha_cc | lt_clash

set_option maxHeartbeats 4000000 in
theorem otf_bvEq : [] ⊢ₕ (∀ₕ d u t o o',
    fIsF t (bvP (pv d)) →ₕ o =ₕ u →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_apply ots_bv; ha_split
  all_goals first | ha_cc | lt_clash

set_option maxHeartbeats 4000000 in
theorem otf_pv : [] ⊢ₕ (∀ₕ d u t o o' a,
    fIsF t (pvP (pv a)) →ₕ fIsF o (pvP (pv a)) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_apply ots_pv; ha_split; ha_cc

set_option maxHeartbeats 4000000 in
theorem otf_z : [] ⊢ₕ (∀ₕ d u t o o',
    fIsF t zP →ₕ fIsF o zP →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_apply ots_z; ha_split; ha_cc

set_option maxHeartbeats 4000000 in
theorem otf_s : [] ⊢ₕ (∀ₕ d u n t o o' w r,
    (∀ₕ t o o', t <ₕ n →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    t <ₕ tS n →ₕ fIsF t (sP (pv w)) →ₕ fIsF o (sP (pv r)) →ₕ OpenTm (pv d) (pv w) (pv u) (pv r) →ₕ
    OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_have sz_s; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ots_s; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem otf_a : [] ⊢ₕ (∀ₕ d u n t o o' w v r q,
    (∀ₕ t o o', t <ₕ n →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    t <ₕ tS n →ₕ fIsF t (aP (pv w) (pv v)) →ₕ fIsF o (aP (pv r) (pv q)) →ₕ
    OpenTm (pv d) (pv w) (pv u) (pv r) →ₕ OpenTm (pv d) (pv v) (pv u) (pv q) →ₕ
    OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 3) (#h 6)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 1) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 2) (#h 7)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_a; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ots_a; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem otf_m : [] ⊢ₕ (∀ₕ d u n t o o' w v r q,
    (∀ₕ t o o', t <ₕ n →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    t <ₕ tS n →ₕ fIsF t (mP (pv w) (pv v)) →ₕ fIsF o (mP (pv r) (pv q)) →ₕ
    OpenTm (pv d) (pv w) (pv u) (pv r) →ₕ OpenTm (pv d) (pv v) (pv u) (pv q) →ₕ
    OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 3) (#h 6)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 1) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 2) (#h 7)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_m; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ots_m; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem ot_fun_b : [] ⊢ₕ (∀ₕ d u n t o o', t <ₕ n →ₕ OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp
  apply Proves.allI; ha_simp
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
    t_apply inv_ot
    ha_split
    · first | t_back otf_bvLt | (apply Proves.symm; t_back otf_bvLt)
    · first | t_back otf_bvGt | (apply Proves.symm; t_back otf_bvGt)
    · first | t_back otf_bvEq | (apply Proves.symm; t_back otf_bvEq)
    · first | t_back otf_pv | (apply Proves.symm; t_back otf_pv)
    · first | t_back otf_z | (apply Proves.symm; t_back otf_z)
    · first | t_back otf_s | (apply Proves.symm; t_back otf_s)
    · first | t_back otf_a | (apply Proves.symm; t_back otf_a)
    · first | t_back otf_m | (apply Proves.symm; t_back otf_m)

theorem ot_fun : [] ⊢ₕ (∀ₕ d u t o o', OpenTm (pv d) (pv t) (pv u) (pv o) →ₕ OpenTm (pv d) (pv t) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- `o', o, t, u, d` are `0, …, 4`
  ha_inst ot_fun_b at [var 4, var 3, succ (var 2), var 2, var 1, var 0]
  ha_inst lt_succ_self at [var 2]
  t_simp; ha_simp
  exact Proves.impE (Proves.impE (Proves.impE (#h 1) (#h 0)) (#h 3)) (#h 2)

set_option maxHeartbeats 4000000 in
theorem off_eq : [] ⊢ₕ (∀ₕ d u φ o o' w v r q,
    fIsF φ (eqP (pv w) (pv v)) →ₕ fIsF o (eqP (pv r) (pv q)) →ₕ
    OpenTm (pv d) (pv w) (pv u) (pv r) →ₕ OpenTm (pv d) (pv v) (pv u) (pv q) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- `ot_fun` at the two sides (`q r v w o' o φ u d` are `0, …, 8`)
  ha_inst ot_fun at [var 8, var 7, var 3, var 1]
  ha_inst ot_fun at [var 8, var 7, var 2, var 0]
  t_simp
  ha_split
  t_apply ofs_eq; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem off_bot : [] ⊢ₕ (∀ₕ d u φ o o',
    fIsF φ botP →ₕ fIsF o botP →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  ha_split
  t_apply ofs_bot; ha_split; ha_cc

set_option maxHeartbeats 4000000 in
theorem off_and : [] ⊢ₕ (∀ₕ u n φ d o o' α β α' β',
    (∀ₕ φ d o o', φ <ₕ n →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    φ <ₕ tS n →ₕ fIsF φ (andP (pv α) (pv β)) →ₕ fIsF o (andP (pv α') (pv β')) →ₕ
    OpenFm (pv d) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv β) (pv u) (pv β') →ₕ
    OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 3) (#h 6)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 6) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 1) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 2) (#h 7)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 6) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_and; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ofs_and; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem off_or : [] ⊢ₕ (∀ₕ u n φ d o o' α β α' β',
    (∀ₕ φ d o o', φ <ₕ n →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    φ <ₕ tS n →ₕ fIsF φ (orP (pv α) (pv β)) →ₕ fIsF o (orP (pv α') (pv β')) →ₕ
    OpenFm (pv d) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv β) (pv u) (pv β') →ₕ
    OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 3) (#h 6)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 6) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 1) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 2) (#h 7)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 6) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_or; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ofs_or; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem off_imp : [] ⊢ₕ (∀ₕ u n φ d o o' α β α' β',
    (∀ₕ φ d o o', φ <ₕ n →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    φ <ₕ tS n →ₕ fIsF φ (impP (pv α) (pv β)) →ₕ fIsF o (impP (pv α') (pv β')) →ₕ
    OpenFm (pv d) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv β) (pv u) (pv β') →ₕ
    OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 3) (#h 6)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 6) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 1) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 2) (#h 7)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := var 6) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_imp; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ofs_imp; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem off_ex : [] ⊢ₕ (∀ₕ u n φ d o o' α α',
    (∀ₕ φ d o o', φ <ₕ n →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    φ <ₕ tS n →ₕ fIsF φ (exP (pv α)) →ₕ fIsF o (exP (pv α')) →ₕ
    OpenFm (ps (pv d)) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 1) (#h 5)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := succ (var 4)) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_ex; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ofs_ex; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem off_all : [] ⊢ₕ (∀ₕ u n φ d o o' α α',
    (∀ₕ φ d o o', φ <ₕ n →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') →ₕ
    φ <ₕ tS n →ₕ fIsF φ (allP (pv α)) →ₕ fIsF o (allP (pv α')) →ₕ
    OpenFm (ps (pv d)) (pv α) (pv u) (pv α') →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- the induction hypothesis at the subterms (forward chaining finds too many instances)
  refine Proves.cut (Proves.allE (t := var 1) (#h 5)) ?_; try ha_simp
  refine Proves.cut (Proves.allE (t := succ (var 4)) (#h 0)) (Proves.drop2 ?_); try ha_simp
  refine Proves.cut (Proves.allE (t := var 0) (#h 0)) (Proves.drop2 ?_); try ha_simp
  ha_split
  t_have sz_all; ha_chain
  t_have lt_bvd; ha_chain
  t_apply ofs_all; ha_split
  ha_chain

set_option maxHeartbeats 4000000 in
theorem of_fun_b : [] ⊢ₕ (∀ₕ u n φ d o o', φ <ₕ n →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp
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
    t_apply inv_of
    ha_split
    · first | t_back off_eq | (apply Proves.symm; t_back off_eq)
    · first | t_back off_bot | (apply Proves.symm; t_back off_bot)
    · first | t_back off_and | (apply Proves.symm; t_back off_and)
    · first | t_back off_or | (apply Proves.symm; t_back off_or)
    · first | t_back off_imp | (apply Proves.symm; t_back off_imp)
    · first | t_back off_ex | (apply Proves.symm; t_back off_ex)
    · first | t_back off_all | (apply Proves.symm; t_back off_all)

theorem of_fun : [] ⊢ₕ (∀ₕ d u φ o o', OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ OpenFm (pv d) (pv φ) (pv u) (pv o') →ₕ o =ₕ o') 0 := by
  t_simp; ha_intros
  -- `o', o, φ, u, d` are `0, …, 4`
  ha_inst of_fun_b at [var 3, succ (var 2), var 2, var 4, var 1, var 0]
  ha_inst lt_succ_self at [var 2]
  t_simp; ha_simp
  exact Proves.impE (Proves.impE (Proves.impE (#h 1) (#h 0)) (#h 3)) (#h 2)

end PC
