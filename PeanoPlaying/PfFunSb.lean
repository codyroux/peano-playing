import PeanoPlaying.PfInvSb

/-!
# Functionality of shifting and substitution

`sh_fun`: two shift derivations from the same input give the same result;
`sb_fun`: the same for substitution. By induction over the first derivation
(`der_ind`); the second is inverted by `der_inv` + `inv_sh`/`inv_sb` (7 or 8 cases
instead of 29), the induction hypothesis is applied by hand at the premises
(`s_ihk`, `inst_front`, premises modulo equalities by `ha_cc`), and the variable
cases are arithmetic (`ha_ring`, `lt_ne`).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000


/-- Functionality of shifting, of a reduction fact `x` (flat pair atoms). -/
def funShP : HA.Formula :=
  (∀ₕ c d t r p3 p2 p1, fPF t r p3 →ₕ fPF d p3 p2 →ₕ fPF c p2 p1 →ₕ fPF (tN 0) p1 (lv 0) →ₕ
      ∀ₕ r' q3 q2 q1 y, fPF t r' q3 →ₕ fPF d q3 q2 →ₕ fPF c q2 q1 →ₕ fPF (tN 0) q1 y →ₕ fDerRd y →ₕ
        r =ₕ r') 1

/-- `wb_simp` with a large step budget (big contexts). -/
macro "wbb_simp" : tactic => `(tactic| simp (config := {maxSteps := 10000000}) only [fDerRd, fDerWB, WhH, WnH, WBH, fEx, fAll, fAnd, fOr, fImp, fEq, fBot, tAdd, tMul, tS, tZ, tN, fAnds, fOrs, fPF, fEF, letPF, buildF, fIsF, fPremF, fTag, fLt, shP, sbP, whP, wnP, numP, rectP, pv, pn, ps, pp, lv, Nat.reduceSub, Nat.reduceAdd, fRuleRd])

open Lean Elab Tactic Meta in
/-- `inv_front L`: the front hypothesis is `rule JustRed s t i y`, with `pair(k, q, y)` in the context;
add the instance of the inversion lemma `L` at `s t i y q` and discharge its premises. -/
elab "inv_front " L:ident : tactic => do
  let g ← getMainGoal
  let xs ← g.withContext do
    let (Γ, _) ← CC.goalParts g
    let es ← CC.listElems Γ
    let some h := es[0]? | throwError "inv_front: empty context"
    let args := h.getAppArgs
    unless h.isAppOf ``Formula.rule && args.size == 5 do throwError "inv_front: no rule at the front"
    let y := args[4]!
    let mut q? : Option Expr := none
    for e in es do
      if e.isAppOf ``Formula.pair then
        let a := e.getAppArgs
        if a.size == 3 && (← isDefEq a[2]! y) then q? := some a[1]!
    let some q := q? | throwError "inv_front: no tag pair"
    pure #[args[1]!, args[2]!, args[3]!, y, q]
  let mut ws : Array (TSyntax `term) := #[]
  for e in xs do
    let e ← instantiateMVars e
    let some nn := e.app1? ``Tm.var | throwError "inv_front: not a variable"
    let some k ← (evalNat nn).run | throwError "inv_front: not a literal"
    ws := ws.push (← `(HA.Tm.var $(Syntax.mkNumLit (toString k))))
  evalTactic (← `(tactic| ha_inst $L at [$ws,*]))
  evalTactic (← `(tactic| ((try wbb_simp); (try ha_simp))))
  evalTactic (← `(tactic| repeat ha_mp))

theorem lt_add_succ {Γ : List Formula} (a b : Tm) : Proves Γ (Formula.lt a (add a (succ b))) := by
  unfold Formula.lt
  refine Proves.exI (t := b) ?_
  ha_simp
  try exact Proves.refl

/-- Discharge the premises of the front implication, modulo equalities. -/
macro "dis_cc" : tactic => `(tactic|
  repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_))

/-- Invert the derivation at the front (`der_inv`), keeping the rule application folded. -/
macro "inv_der" : tactic => `(tactic| (
  ha_inv
  apply Proves.exL; try ha_simp
  apply Proves.exL; try ha_simp
  apply Proves.exL; try ha_simp
  apply Proves.andL))

set_option maxHeartbeats 400000000 in
theorem funSh_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ funShP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    funShP.pat (.var 0))))) := by
  simp only [funShP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  all_goals (ha_intros; inv_der; inv_front inv_sh; ha_split)
  all_goals first | ha_cc | skip

  · -- below / above: `j < c` and `j = c + m`
    refine Proves.cut (φ := var 19 ≐ add (var 8) (var 6)) (by ha_cc) ?_
    refine Proves.cut (φ := var 21 ≐ var 8) (by ha_cc) ?_
    refine Proves.cut (φ := var 8 ≐ add (var 8) (succ (add (var 6) (var 12)))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 8) (add (var 6) (var 12))) (Proves.hyp List.mem_cons_self)
  · -- above / below
    refine Proves.cut (φ := var 7 ≐ add (var 21) (var 19)) (by ha_cc) ?_
    refine Proves.cut (φ := var 9 ≐ var 21) (by ha_cc) ?_
    refine Proves.cut (φ := var 21 ≐ add (var 21) (succ (add (var 19) (var 0)))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 21) (add (var 19) (var 0))) (Proves.hyp List.mem_cons_self)
  · -- above / above
    refine Proves.cut (φ := add (var 20) (var 18) ≐ add (var 8) (var 6)) (by ha_cc) ?_
    refine Proves.cut (φ := var 19 ≐ var 7) (by ha_cc) ?_
    refine Proves.cut (φ := add (add (var 20) (var 18)) (var 19) ≐ add (add (var 8) (var 6)) (var 7)) (by ha_ring) ?_
    ha_cc
  · -- lam
    s_ihk 0 [var 0]
    s_ihk 2 [var 20]
    inst_front [succ (var 36), var 35, var 33, var 32, var 23, var 22, var 21]
    dis_cc
    inst_front [var 12, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- unary (4)
    s_ihk 0 [var 0]
    s_ihk 2 [var 18]
    inst_front [var 31, var 30, var 29, var 28, var 21, var 20, var 19]
    dis_cc
    inst_front [var 10, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- unary (7)
    s_ihk 0 [var 0]
    s_ihk 2 [var 18]
    inst_front [var 31, var 30, var 29, var 28, var 21, var 20, var 19]
    dis_cc
    inst_front [var 10, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- unary (8)
    s_ihk 0 [var 0]
    s_ihk 2 [var 18]
    inst_front [var 31, var 30, var 29, var 28, var 21, var 20, var 19]
    dis_cc
    inst_front [var 10, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- binary
    s_ihk 0 [var 0]
    s_ihk 0 [var 4]
    s_ihk 2 [var 26]
    inst_front [var 47, var 46, var 44, var 42, var 29, var 28, var 27]
    dis_cc
    inst_front [var 16, var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 30]
    inst_front [var 47, var 46, var 45, var 43, var 33, var 32, var 31]
    dis_cc
    inst_front [var 17, var 7, var 6, var 5, var 4]
    dis_cc
    ha_cc
  · -- binary
    s_ihk 0 [var 0]
    s_ihk 0 [var 4]
    s_ihk 2 [var 26]
    inst_front [var 47, var 46, var 44, var 42, var 29, var 28, var 27]
    dis_cc
    inst_front [var 16, var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 30]
    inst_front [var 47, var 46, var 45, var 43, var 33, var 32, var 31]
    dis_cc
    inst_front [var 17, var 7, var 6, var 5, var 4]
    dis_cc
    ha_cc
  · -- rect
    s_ihk 0 [var 0]
    s_ihk 0 [var 4]
    s_ihk 0 [var 8]
    s_ihk 2 [var 33]
    inst_front [var 62, var 61, var 58, var 55, var 36, var 35, var 34]
    dis_cc
    inst_front [var 22, var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 37]
    inst_front [var 62, var 61, var 59, var 56, var 40, var 39, var 38]
    dis_cc
    inst_front [var 23, var 7, var 6, var 5, var 4]
    dis_cc
    s_ihk 2 [var 41]
    inst_front [var 62, var 61, var 60, var 57, var 44, var 43, var 42]
    dis_cc
    inst_front [var 24, var 11, var 10, var 9, var 8]
    dis_cc
    ha_cc

/-- **Shifting is functional.** -/
theorem sh_fun : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ funShP.pat (.var 0)) :=
  HA.der_ind JustRed funShP funSh_step



/-- Functionality of substitution, of a reduction fact `x` (flat pair atoms). -/
def funSbP : HA.Formula :=
  (∀ₕ k t u r p3 p2 p1, fPF u r p3 →ₕ fPF t p3 p2 →ₕ fPF k p2 p1 →ₕ fPF (tN 1) p1 (lv 0) →ₕ
      ∀ₕ r' q3 q2 q1 y, fPF u r' q3 →ₕ fPF t q3 q2 →ₕ fPF k q2 q1 →ₕ fPF (tN 1) q1 y →ₕ fDerRd y →ₕ
        r =ₕ r') 1

set_option maxHeartbeats 400000000 in
theorem funSb_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ funSbP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    funSbP.pat (.var 0))))) := by
  simp only [funSbP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  all_goals (ha_intros; inv_der; inv_front inv_sb; ha_split)
  all_goals first | ha_cc | skip
  · -- below / itself
    refine Proves.cut (φ := var 22 ≐ var 11) (by ha_cc) ?_
    refine Proves.cut (φ := var 24 ≐ var 11) (by ha_cc) ?_
    refine Proves.cut (φ := var 24 ≐ add (var 24) (succ (var 15))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 24) (var 15)) (Proves.hyp List.mem_cons_self)
  · -- below / above
    refine Proves.cut (φ := var 19 ≐ succ (add (var 8) (var 6))) (by ha_cc) ?_
    refine Proves.cut (φ := var 21 ≐ var 8) (by ha_cc) ?_
    refine Proves.cut (φ := var 8 ≐ add (var 8) (succ (succ (add (var 6) (var 12))))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 8) (succ (add (var 6) (var 12)))) (Proves.hyp List.mem_cons_self)
  · -- itself / below
    refine Proves.cut (φ := var 7 ≐ var 24) (by ha_cc) ?_
    refine Proves.cut (φ := var 9 ≐ var 24) (by ha_cc) ?_
    refine Proves.cut (φ := var 24 ≐ add (var 24) (succ (var 0))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 24) (var 0)) (Proves.hyp List.mem_cons_self)
  · -- itself / itself: functionality of shifting
    s_ihk 0 [var 0]
    s_ihk 1 [var 15]
    ha_inst sh_fun at [var 15]
    simp only [funShP, HA.Formula.pat]; (try wbb_simp); ha_simp
    ha_mp
    inst_front [zero, var 26, var 25, var 24, var 18, var 17, var 16]
    dis_cc
    inst_front [var 9, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- itself / above
    refine Proves.cut (φ := var 23 ≐ succ (add (var 8) (var 6))) (by ha_cc) ?_
    refine Proves.cut (φ := var 8 ≐ var 23) (by ha_cc) ?_
    refine Proves.cut (φ := var 23 ≐ add (var 23) (succ (var 6))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 23) (var 6)) (Proves.hyp List.mem_cons_self)
  · -- above / below
    refine Proves.cut (φ := var 7 ≐ succ (add (var 21) (var 19))) (by ha_cc) ?_
    refine Proves.cut (φ := var 9 ≐ var 21) (by ha_cc) ?_
    refine Proves.cut (φ := var 21 ≐ add (var 21) (succ (succ (add (var 19) (var 0))))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 21) (succ (add (var 19) (var 0)))) (Proves.hyp List.mem_cons_self)
  · -- above / itself
    refine Proves.cut (φ := var 11 ≐ succ (add (var 23) (var 21))) (by ha_cc) ?_
    refine Proves.cut (φ := var 11 ≐ var 23) (by ha_cc) ?_
    refine Proves.cut (φ := var 23 ≐ add (var 23) (succ (var 21))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ (var 23) (var 21)) (Proves.hyp List.mem_cons_self)
  · -- lam
    s_ihk 0 [var 0]
    s_ihk 2 [var 20]
    inst_front [succ (var 36), var 34, var 33, var 32, var 23, var 22, var 21]
    dis_cc
    inst_front [var 12, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- unary (4)
    s_ihk 0 [var 0]
    s_ihk 2 [var 18]
    inst_front [var 31, var 30, var 29, var 28, var 21, var 20, var 19]
    dis_cc
    inst_front [var 10, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- unary (7)
    s_ihk 0 [var 0]
    s_ihk 2 [var 18]
    inst_front [var 31, var 30, var 29, var 28, var 21, var 20, var 19]
    dis_cc
    inst_front [var 10, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- unary (8)
    s_ihk 0 [var 0]
    s_ihk 2 [var 18]
    inst_front [var 31, var 30, var 29, var 28, var 21, var 20, var 19]
    dis_cc
    inst_front [var 10, var 3, var 2, var 1, var 0]
    dis_cc
    ha_cc
  · -- binary (1)
    s_ihk 0 [var 0]
    s_ihk 0 [var 4]
    s_ihk 2 [var 26]
    inst_front [var 47, var 45, var 44, var 42, var 29, var 28, var 27]
    dis_cc
    inst_front [var 16, var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 30]
    inst_front [var 47, var 46, var 44, var 43, var 33, var 32, var 31]
    dis_cc
    inst_front [var 17, var 7, var 6, var 5, var 4]
    dis_cc
    ha_cc
  · -- binary (6)
    s_ihk 0 [var 0]
    s_ihk 0 [var 4]
    s_ihk 2 [var 26]
    inst_front [var 47, var 45, var 44, var 42, var 29, var 28, var 27]
    dis_cc
    inst_front [var 16, var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 30]
    inst_front [var 47, var 46, var 44, var 43, var 33, var 32, var 31]
    dis_cc
    inst_front [var 17, var 7, var 6, var 5, var 4]
    dis_cc
    ha_cc
  · -- rect
    s_ihk 0 [var 0]
    s_ihk 0 [var 4]
    s_ihk 0 [var 8]
    s_ihk 2 [var 33]
    inst_front [var 62, var 59, var 58, var 55, var 36, var 35, var 34]
    dis_cc
    inst_front [var 22, var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 37]
    inst_front [var 62, var 60, var 58, var 56, var 40, var 39, var 38]
    dis_cc
    inst_front [var 23, var 7, var 6, var 5, var 4]
    dis_cc
    s_ihk 2 [var 41]
    inst_front [var 62, var 61, var 58, var 57, var 44, var 43, var 42]
    dis_cc
    inst_front [var 24, var 11, var 10, var 9, var 8]
    dis_cc
    ha_cc
/-- **Substitution is functional.** -/
theorem sb_fun : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ funSbP.pat (.var 0)) :=
  HA.der_ind JustRed funSbP funSb_step

end PC
