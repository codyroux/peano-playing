import PeanoPlaying.PfBundle

/-!
# Stage D: tools for proving the fixed lemmas

* `renσ` on literals (`renσ_cons_zero`, `renσ_cons_succ`);
* the seven fixed objects of `K` with folded pairing and `der` atoms
  (`objX_eq`), as the HA proofs (`PfWB.lean` style) expect;
* `d_norm`: unfold a fixed lemma `F_C_L` to a raw HA goal (substitutions pushed in).
-/

namespace PC
open HA Rz Rz.DSL D PT

set_option maxRecDepth 100000

@[simp] theorem renσ_cons_zero (a : Nat) (l : List Nat) : renσ (a :: l) 0 = .var a := rfl
@[simp] theorem renσ_cons_succ (a : Nat) (l : List Nat) (j : Nat) : renσ (a :: l) (j + 1) = renσ l j := rfl

/-! ## The objects of `K` with folded pairing and `der` atoms -/

set_option maxHeartbeats 4000000 in
theorem objNormEx_eq : objNormEx =
    (∃ₕ m, ∃ₕ y, WnH (pv (lv 0)) (pv y) ∧ₕ buildF (numP (pv y) (pv m)) fDerRd) 1 := by
  simp [objNormEx, NormD, fDer, fRule, ruleσ_eq, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

set_option maxHeartbeats 4000000 in
theorem objApp_eq : objApp = (fIsF (lv 2) (pp (pn 1) (pp (pv (lv 0)) (pv (lv 1))))) 3 := by
  simp [objApp, fP, HA.Formula.pair, lv]

set_option maxHeartbeats 4000000 in
theorem objFst_eq : objFst = (fIsF (lv 1) (pp (pn 7) (pv (lv 0)))) 2 := by
  simp [objFst, fP, HA.Formula.pair, lv]

set_option maxHeartbeats 4000000 in
theorem objSnd_eq : objSnd = (fIsF (lv 1) (pp (pn 8) (pv (lv 0)))) 2 := by
  simp [objSnd, fP, HA.Formula.pair, lv]

set_option maxHeartbeats 4000000 in
theorem objClosed_eq : objClosed = (buildF (shP (pn 0) (pn 1) (pv (lv 0)) (pv (lv 0))) fDerRd) 1 := by
  simp [objClosed, fDerRed, fDer, fRule, ruleσ_eq, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

set_option maxHeartbeats 4000000 in
theorem objSb_eq : objSb = (buildF (sbP (pn 0) (pv (lv 0)) (pv (lv 1)) (pv (lv 2))) fDerRd) 3 := by
  simp [objSb, fDerRed, fDer, fRule, ruleσ_eq, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

set_option maxHeartbeats 4000000 in
theorem objWh_eq : objWh = (buildF (whP (pv (lv 0)) (pv (lv 1))) fDerRd) 2 := by
  simp [objWh, fDerRed, fDer, fRule, ruleσ_eq, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

/-- Unfold a fixed lemma to a raw HA goal: the lemma shape, the object formulas (in
`der` form), the DSL, and the renamings. -/
macro "d_norm" : tactic => `(tactic| (
  simp only [hornFm, exHornFm, allN, impChain, andChain, objNormEx_eq, objApp_eq, objFst_eq, objSnd_eq,
    objClosed_eq, objSb_eq, objWh_eq, objNum, objZr, objSc, objRect, objWB, objPair, objLam, objSb1, objSh,
    objPN1, objPN2, objPairAt, objPairAt0, objPairAt3, objEqAt, objSuccAt, objZeroAt, HA.Tm.num]
  simp only [fDerRd, fDerWB, WhH, WnH, WBH, fEx, fAll, fAnd, fOr, fImp, fEq, fBot, tAdd, tMul, tS, tZ, tN,
    buildF, fIsF, letPF, fPF, shP, sbP, whP, wnP, numP, rectP, pv, pn, ps, pp, lv, Nat.reduceSub, Nat.reduceAdd]
  try ha_simp
  try simp only [renσ_cons_zero, renσ_cons_succ]
  try ha_simp))

set_option maxRecDepth 100000 in
theorem mono_JustRed : HA.monoCheck 0 JustRed = true := by decide

/-- Invert the reduction derivation of the context; tag clashes close. -/
macro "inv_red" : tactic => `(tactic| (
  ha_split
  ha_inv
  ha_split
  unfold_red
  ha_split
  all_goals first
    | ha_cc
    | (ha_chain
       all_goals ha_search)))

/-- Close a disjunction of atoms from the context. -/
syntax "ha_disj" : tactic
macro_rules
  | `(tactic| ha_disj) => `(tactic| first
    | ha_cc
    | (apply HA.Proves.orI₁; ha_disj)
    | (apply HA.Proves.orI₂; ha_disj))

/-- `ha_auto`, also through disjunctions of atoms (tags). -/
macro "ha_auto2" : tactic => `(tactic| repeat' (first
  | ha_cc
  | (ha_wit; ha_simp)
  | apply HA.Proves.andI
  | ha_disj))

/-- Try the disjuncts of the goal in turn, with `ha_auto2`. -/
syntax "ha_search2" : tactic
macro_rules
  | `(tactic| ha_search2) => `(tactic| first
    | (ha_auto2; done)
    | (apply HA.Proves.orI₁; ha_search2)
    | (apply HA.Proves.orI₂; ha_search2))

/-- Derive a reduction fact by one rule. -/
macro "intro_red" : tactic => `(tactic| (
  ha_build mono_JustRed
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_red
    ha_search2)))

/-- Try the standard proofs of a small fixed lemma (after `d_norm`). -/
macro "d_auto" : tactic => `(tactic| (
  ha_intros
  first
    | (ha_auto; done)
    | (inv_red; done)
    | (ha_split; intro_red; done)
    | (ha_split; ha_chain; ha_auto; done)
    | (ha_split; ha_auto2; all_goals intro_red; done)))

end PC
