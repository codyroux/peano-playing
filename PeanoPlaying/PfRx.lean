import PeanoPlaying.PfSubst5

/-!
# Weak-head expansion at arrow types

The arrow case of `red_expand`, as a derived rule over any context `G`:
if `Red_B` is closed under weak-head expansion, so is
`Red_{A→B}(x) = ∀y. Red_A(y) ⊃ ∀z. App(x, y, z) ⊃ Red_B(z)`.

Two fixed object lemmas are used: `∀r y. ∃z. App(r, y, z)` (`Lapp`) and the
congruence `∀t r y z z'. t ⟶wh r ⊃ App(t, y, z) ⊃ App(r, y, z') ⊃ z ⟶wh z'`
(`Lcong`, with renamed occurrences of the fixed codes, see `CongFacts`).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

/-! ## The fixed lemmas, and the statement -/

/-- The fixed congruence lemma
`L = ∀t r y z z'. t ⟶wh r ⊃ App(t, y, z) ⊃ App(r, y, z') ⊃ z ⟶wh z'`, with
its four occurrences of the fixed codes as renamings: `wh` by `[3, 4]`, `ap`
by `[1, 2, 4]` and `[0, 2, 3]`, `wh` by `[0, 1]` (`bv j ↦ bv ρ[j]`). -/
def CongFacts (wh ap L : PT) : F :=
  ∃ₕ B R1 R2 W1 A1 A2 W2 g1 g1b g2 g2b g2c g3 g3b g3c g4 g4b,
    SAllN (pn 5) (pv B) L ∧ₕ fIsF B (impP (pv W1) (pv R1)) ∧ₕ fIsF R1 (impP (pv A1) (pv R2)) ∧ₕ
    fIsF R2 (impP (pv A2) (pv W2)) ∧ₕ
    RenFm (pn 0) (pv g1) wh (pv W1) ∧ₕ fIsF g1 (cnsP (pn 3) (pv g1b)) ∧ₕ fIsF g1b (cnsP (pn 4) (pn 0)) ∧ₕ
    RenFm (pn 0) (pv g2) ap (pv A1) ∧ₕ fIsF g2 (cnsP (pn 1) (pv g2b)) ∧ₕ fIsF g2b (cnsP (pn 2) (pv g2c)) ∧ₕ
    fIsF g2c (cnsP (pn 4) (pn 0)) ∧ₕ
    RenFm (pn 0) (pv g3) ap (pv A2) ∧ₕ fIsF g3 (cnsP (pn 0) (pv g3b)) ∧ₕ fIsF g3b (cnsP (pn 2) (pv g3c)) ∧ₕ
    fIsF g3c (cnsP (pn 3) (pn 0)) ∧ₕ
    RenFm (pn 0) (pv g4) wh (pv W2) ∧ₕ fIsF g4 (cnsP (pn 0) (pv g4b)) ∧ₕ fIsF g4b (cnsP (pn 1) (pn 0)) ∧ₕ
    LocClosedFm (pn 0) L ∧ₕ Deriv (pn 0) L


/-- `Red` (code `ρ`, one dangling index) is closed under weak-head expansion,
as a derived rule over any context `G`: from `G ⊢ t ⟶wh r` (`w`, the code
`wh[r, t]`) and `G ⊢ ρ[r]`, `G ⊢ ρ[t]`. -/
def RXF (wh ρ : PT) : F :=
  ∀ₕ G t r m l w ρt ρr, ClosedTm (pv t) →ₕ ClosedTm (pv r) →ₕ fIsF m (cnsP (pv t) (pn 0)) →ₕ
    fIsF l (cnsP (pv r) (pv m)) →ₕ SubFm (pn 0) (pv l) wh (pv w) →ₕ
    OpenFm (pn 0) ρ (pv t) (pv ρt) →ₕ OpenFm (pn 0) ρ (pv r) (pv ρr) →ₕ
    Deriv (pv G) (pv w) →ₕ Deriv (pv G) (pv ρr) →ₕ Deriv (pv G) (pv ρt)

/-- Unfold the tables and the packaged statements. -/
macro "r_simp" : tactic => `(tactic| ((try simp only [CongFacts, RXF]); s_simp))

/-! ## Explicit instantiation

`s_use T at [ws]`: instantiate the lemma `T` at `ws` and discharge each of its
premises by a hypothesis that is syntactically equal to it (no search). -/

open Lean Elab Tactic Meta CC in
/-- `#h 0` is `A ⊃ B` and `A` is a hypothesis: replace `#h 0` by `B`. -/
elab "ha_mp" : tactic => do
  let g ← getMainGoal
  let i ← g.withContext do
    let (Γ, _) ← goalParts g
    let es ← listElems Γ
    let some h0 := es[0]? | throwError "ha_mp: empty context"
    let some (a, _) := h0.app2? ``Formula.imp | throwError "ha_mp: not an implication"
    let mut found : Option Nat := none
    for j in [1:es.size] do
      if es[j]! == a then found := some j; break
    match found with
    | some j => pure j
    | none => throwError m!"ha_mp: premise not in context: {a}"
  let n := Syntax.mkNumLit (toString i)
  evalTactic (← `(tactic| refine Proves.cut (Proves.impE (#h 0) (#h $n)) (Proves.drop2 ?_)))

open Lean Elab Tactic Meta CC in
/-- Fail, showing the premise, when `#h 0` is still an implication. -/
elab "ha_noimp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (Γ, _) ← goalParts g
    let es ← listElems Γ
    if let some h0 := es[0]? then
      if let some (a, _) := h0.app2? ``Formula.imp then
        throwError m!"s_use: premise not discharged: {a}"

open Lean Elab Tactic Meta CC in
/-- Close the goal by a hypothesis syntactically equal to it. -/
elab "ha_hyp" : tactic => do
  let g ← getMainGoal
  let i ← g.withContext do
    let (Γ, φ) ← goalParts g
    let φ ← instantiateMVars φ
    let es ← listElems Γ
    let mut found : Option Nat := none
    for j in [0:es.size] do
      if es[j]! == φ then found := some j; break
    match found with
    | some j => pure j
    | none => throwError m!"ha_hyp: not in context: {φ}"
  let n := Syntax.mkNumLit (toString i)
  evalTactic (← `(tactic| exact #h $n))

macro "s_use " t:term " at " "[" ws:term,* "]" : tactic => `(tactic| (
  ha_inst $t at [$ws,*]
  r_simp; (try ha_simp)
  repeat ha_mp
  ha_noimp))

/-- Split a conjunction at the front, keeping the rest at the front. -/
theorem Proves.andL' {Γ : List Formula} {φ ψ θ : Formula} (h : Proves (ψ :: φ :: Γ) θ) :
    Proves ((φ ⋏ ψ) :: Γ) θ := by
  apply Proves.andL
  refine Proves.weaken h ?_
  intro δ hδ
  simp only [List.mem_cons] at hδ ⊢
  rcases hδ with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- `s_open k`: open the `k` existentials of the front hypothesis, then split the
conjunction under them (the conjuncts themselves are kept whole). -/
macro "s_open " n:num : tactic => `(tactic| (
  iterate $n (apply Proves.exL; try ha_simp)
  repeat (apply Proves.andL')))

/-! ## Chains of openings are substitutions -/

set_option maxHeartbeats 4000000 in
/-- Opening `φ` at `2, 1, 0` by `t, a, b` is substituting `[b, a, t]` (the
singletons `[a]`, `[b]` given). -/
theorem open3_sub_c : [] ⊢ₕ (∀ₕ φ t a b φ1 φ2 φ3 l1 l2 l3 la lb,
    OpenFm (pn 2) (pv φ) (pv t) (pv φ1) →ₕ OpenFm (pn 1) (pv φ1) (pv a) (pv φ2) →ₕ
    OpenFm (pn 0) (pv φ2) (pv b) (pv φ3) →ₕ
    fIsF l1 (cnsP (pv t) (pn 0)) →ₕ fIsF l2 (cnsP (pv a) (pv l1)) →ₕ fIsF l3 (cnsP (pv b) (pv l2)) →ₕ
    fIsF la (cnsP (pv a) (pn 0)) →ₕ SLen (pv la) (pn 1) →ₕ fIsF lb (cnsP (pv b) (pn 0)) →ₕ SLen (pv lb) (pn 1) →ₕ
    LocClosedFm (pn 3) (pv φ) →ₕ SClTm (pv t) →ₕ SClTm (pv a) →ₕ SClTm (pv b) →ₕ
    SubFm (pn 0) (pv l3) (pv φ) (pv φ3)) 0 := by
  s_simp; ha_intros
  -- `lb la l3 l2 l1 φ3 φ2 φ1 b a t φ` are `0, …, 11`
  s_use cl_ct at [var 10]
  s_use cl_ct at [var 9]
  s_use cl_ct at [var 8]
  s_have ISU_clNil
  s_use ISU_clCons at [var 10, zero, var 4]
  s_use ISU_clCons at [var 9, var 4, var 3]
  -- depth 2, then 1, then 0
  s_use of_sf at [var 10, var 4, var 11, succ (succ zero), var 7]
  s_use open_lc at [var 10, var 11, succ (succ zero), var 7]
  s_use of_sf at [var 9, var 1, var 7, succ zero, var 6]
  s_use sf_cons at [var 4, var 1, var 3, var 9, var 11, succ zero, var 7, var 6]
  s_use open_lc at [var 9, var 7, succ zero, var 6]
  s_use of_sf at [var 8, var 0, var 6, zero, var 5]
  s_use sf_cons at [var 3, var 0, var 2, var 8, var 11, zero, var 6, var 5]
  exact #h 0

/-! ## The fixed lemma `∀r y. ∃z. App(r, y, z)` -/

set_option maxHeartbeats 4000000 in
/-- Functionality of opening, up to an equation between the opened codes. -/
theorem of_fun2 : [] ⊢ₕ (∀ₕ d u φ φ' o o', OpenFm (pv d) (pv φ) (pv u) (pv o) →ₕ
    OpenFm (pv d) (pv φ') (pv u) (pv o') →ₕ φ =ₕ φ' →ₕ o =ₕ o') 0 := by
  s_simp; ha_intros; ha_split
  t_have of_fun; ha_chain

set_option maxHeartbeats 4000000 in
/-- `L = ∀∀∃ap` is derivable: for closed `r, a`, `∃(ap[r, a])` is derivable
(`apr`, `ap2`: the openings of `ap` at `2` by `r`, then at `1` by `a`). -/
theorem app_ex : [] ⊢ₕ (∀ₕ G L L1 L2 ap r a apr ap2,
    fIsF L (allP (pv L1)) →ₕ fIsF L1 (allP (pv L2)) →ₕ fIsF L2 (exP (pv ap)) →ₕ
    LocClosedFm (pn 0) (pv L) →ₕ Deriv (pn 0) (pv L) →ₕ ClosedTm (pv r) →ₕ ClosedTm (pv a) →ₕ
    OpenFm (pn 2) (pv ap) (pv r) (pv apr) →ₕ OpenFm (pn 1) (pv apr) (pv a) (pv ap2) →ₕ
    ∃ₕ e, fIsF e (exP (pv ap2)) ∧ₕ Deriv (pv G) (pv e)) 0 := by
  s_simp; ha_intros
  -- `ap2 apr a r ap L2 L1 L G` are `0, …, 8`
  s_use weak0 at [var 8, var 7]
  s_use lcf_inv_all at [zero, var 7, var 6]
  s_use of_tot at [var 3, var 6, succ zero, zero]
  s_open 1
  -- `M` is `0`; `ap2 apr a r ap L2 L1 L G` are `1, …, 9`
  s_use deriv_allE at [var 9, var 7, var 8, var 4, var 0]
  s_use ofs_all at [zero, var 7, var 4, var 0, var 6]
  s_open 1
  -- `M2` is `0`; `M ap2 apr a r ap L2 L1 L G` are `1, …, 10`
  s_use ofs_ex at [succ zero, var 7, var 5, var 0, var 6]
  s_open 1
  -- `apr'` is `0`; `M2 M ap2 apr a r ap L2 L1 L G` are `1, …, 11`
  s_use of_fun at [succ (succ zero), var 6, var 7, var 0, var 4]
  s_use open_lc at [var 6, var 9, zero, var 2]
  s_use lcf_inv_all at [zero, var 2, var 1]
  s_use of_tot at [var 5, var 1, succ zero, zero]
  s_open 1
  -- `M3` is `0`; `apr' M2 M ap2 apr a r ap L2 L1 L G` are `1, …, 12`
  s_use deriv_allE at [var 12, var 2, var 3, var 6, var 0]
  s_use ofs_ex at [zero, var 2, var 6, var 0, var 1]
  s_open 1
  -- `ap2'` is `0`; `M3 apr' M2 M ap2 apr a r ap L2 L1 L G` are `1, …, 13`
  s_use of_fun2 at [succ zero, var 7, var 2, var 6, var 0, var 5]
  refine Proves.exI (t := var 1) ?_; ha_simp
  apply Proves.andI
  · ha_split; ha_auto
  · ha_hyp

/-! ## Instantiating `Red_{A→B}(r)` -/

set_option maxHeartbeats 4000000 in
theorem deriv_tr : [] ⊢ₕ (∀ₕ G φ ψ, Deriv (pv G) (pv φ) →ₕ ψ =ₕ φ →ₕ Deriv (pv G) (pv ψ)) 0 := by
  s_simp; ha_intros; ha_split; ha_auto

set_option maxHeartbeats 4000000 in
theorem of_tr : [] ⊢ₕ (∀ₕ d φ φ' u o, OpenFm (pv d) (pv φ') (pv u) (pv o) →ₕ φ' =ₕ φ →ₕ
    OpenFm (pv d) (pv φ) (pv u) (pv o)) 0 := by
  s_simp; ha_intros; ha_split; ha_auto

end PC
