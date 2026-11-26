import PeanoPlaying.PfD6

/-!
# Stage D: the substitution lemma (`Lsl`)

`SubLemH`: for closed `u`, `w`, `t[1 := u][0 := w] = t[0 := w][0 := u]`; generalized to index
`k` and proved by induction over the derivation of `Sb(k, t, w, c)`. Variable cases: the value
lemmas `sbv_*` (existence and functionality of substitution). Other cases: invert the other
three substitution facts (`inv_sb_end`), then the induction hypothesis on the parts.
-/
namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000

/-- Functionality of substitution (shift), at the fact `x`: instantiate with the chain of `x`
(`k t u r p3 p2 p1`) and of the second fact (`r' q3 q2 q1 y`). -/
macro "sbfun_at " x:num "[" a:term,* "]" "[" b:term,* "]" : tactic => `(tactic| (
  ha_inst sb_fun at [HA.Tm.var $x]
  simp only [funSbP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [$a,*]
  dis_cc
  inst_front [$b,*]
  dis_cc))
macro "shfun_at " x:num "[" a:term,* "]" "[" b:term,* "]" : tactic => `(tactic| (
  ha_inst sh_fun at [HA.Tm.var $x]
  simp only [funShP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [$a,*]
  dis_cc
  inst_front [$b,*]
  dis_cc))

set_option maxHeartbeats 40000000 in
theorem sbv_lt : [] ⊢ₕ (∀ₕ k u j m t r, fEq (tAdd j (tS m)) k →ₕ fPF (tN 0) j t →ₕ
    SbD (pv k) (pv t) (pv u) (pv r) →ₕ fEq r t) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  cs_use sb_var_lt at [var 5, var 4, var 3, var 2, var 1]
  ha_split
  sbfun_at 0 [var 13, var 9, var 12, var 8, var 3, var 2, var 1] [var 9, var 7, var 6, var 5, var 4]
  ha_cc

set_option maxHeartbeats 40000000 in
theorem sbv_eq : [] ⊢ₕ (∀ₕ k u t r q3 q2 q1 z, fPF u u q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ fPF (tN 0) k t →ₕ
    SbD (pv k) (pv t) (pv u) (pv r) →ₕ fEq r u) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  refine Proves.cut (φ := zero ≐ add zero zero) (by ha_ring) ?_
  ha_inst shId at [var 0]
  simp only [shIdP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 6, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, zero, var 7]
  dis_cc
  cs_use sb_var_eq at [var 7, var 6, var 6, var 5]
  ha_split
  sbfun_at 0 [var 19, var 17, var 18, var 16, var 3, var 2, var 1] [var 18, var 11, var 10, var 9, var 8]
  ha_cc

set_option maxHeartbeats 4000000 in
theorem sb_var_gt' : [] ⊢ₕ (∀ₕ k u j m t t', fEq (tAdd k (tS m)) j →ₕ fPF (tN 0) j t →ₕ
    fPF (tN 0) (tAdd k m) t' →ₕ SbD (pv k) (pv t) (pv u) (pv t')) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  refine Proves.cut (φ := var 3 ≐ succ (add (var 5) (var 2))) (by ha_ring) ?_
  ha_build mono_JustRed
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_red
    iterate 9 apply Proves.orI₂
    apply Proves.orI₁)
  refine Proves.exI (t := var 12) ?_; try ha_simp
  refine Proves.exI (t := var 11) ?_; try ha_simp
  refine Proves.exI (t := var 9) ?_; try ha_simp
  refine Proves.exI (t := var 8) ?_; try ha_simp
  apply Proves.andI
  · ha_cc
  · ha_search2

set_option maxHeartbeats 40000000 in
theorem sbv_gt : [] ⊢ₕ (∀ₕ k u j m t t' r, fEq (tAdd k (tS m)) j →ₕ fPF (tN 0) j t →ₕ fPF (tN 0) (tAdd k m) t' →ₕ
    SbD (pv k) (pv t) (pv u) (pv r) →ₕ fEq r t') 0 := by
  simp only [SbD]; wb_simp; ha_intros
  cs_use sb_var_gt' at [var 6, var 5, var 4, var 3, var 2, var 1]
  ha_split
  sbfun_at 0 [var 14, var 10, var 13, var 8, var 3, var 2, var 1] [var 9, var 7, var 6, var 5, var 4]
  ha_cc

set_option maxHeartbeats 40000000 in
theorem sbv_cl : [] ⊢ₕ (∀ₕ k u t r q3 q2 q1 z, fPF t t q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ
    SbD (pv k) (pv t) (pv u) (pv r) →ₕ fEq r t) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  refine Proves.cut (φ := var 7 ≐ add zero (var 7)) (by ha_ring) ?_
  ha_inst sbId at [var 0]
  simp only [sbIdP, SbD, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 5, var 3, var 2, var 1]
  dis_cc
  inst_front [var 7, var 7, var 6]
  dis_cc
  ha_split
  sbfun_at 0 [var 15, var 13, var 14, var 12, var 3, var 2, var 1] [var 13, var 7, var 6, var 5, var 4]
  ha_cc

set_option maxHeartbeats 40000000 in
theorem shv_cl : [] ⊢ₕ (∀ₕ k w c q3 q2 q1 z, fPF w w q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ
    ShD (pn 0) (pv k) (pv w) (pv c) →ₕ fEq c w) 0 := by
  simp only [ShD]; wb_simp; ha_intros
  refine Proves.cut (φ := zero ≐ add zero zero) (by ha_ring) ?_
  ha_inst shId at [var 0]
  simp only [shIdP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 5, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, zero, var 6]
  dis_cc
  ha_split
  shfun_at 0 [zero, var 14, var 13, var 12, var 3, var 2, var 1] [var 13, var 7, var 6, var 5, var 4]
  ha_cc

open Lean Elab Tactic Meta in
/-- `ha_inv`, of the derivation at position `n` from the end of the context. -/
elab "ha_inv_end " n:num : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← CC.goalParts g
  let ms ← HA.memProofs Γ
  let some (x, mem) := ms[ms.size - 1 - n.getNat]? | throwError "ha_inv_end: out of range"
  let x ← instantiateMVars x
  unless x.isAppOf ``Formula.der do throwError "ha_inv_end: not a derivation"
  let pf ← mkAppM ``Proves.hyp_mem #[mem]
  let e ← mkAppM ``Proves.der_inv #[pf]
  let ty ← inferType e
  let some (_, ψ) := ty.app2? ``Proves | throwError "ha_inv_end"
  let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (CC.mkCons ψ Γ) φ)
  CC.closeWith g (← mkAppM ``Proves.cut #[e, m])
  replaceMainGoal [m.mvarId!]

/-- Invert the derivation at position `n` from the end, by the substitution rules. -/
macro "inv_sb_end " n:num : tactic => `(tactic| (
  ha_inv_end $n
  apply Proves.exL; try ha_simp
  apply Proves.exL; try ha_simp
  apply Proves.exL; try ha_simp
  apply Proves.andL
  inv_front inv_sb
  ha_split))

/-- Prove an existential chain `∃x₁. A₁ ∧ ∃x₂. A₂ ∧ …` (pair atoms, then a derivation)
from the witnesses, closing the atoms by `ha_cc` and the derivation from the context. -/
syntax "ex_chain " "[" term,* "]" : tactic
macro_rules
  | `(tactic| ex_chain [$ws,*]) => do
    let mut tac ← `(tactic| skip)
    for w in ws.getElems do
      tac ← `(tactic| ($tac; refine Proves.exI (t := $w) ?_; (try ha_simp); apply Proves.andI; · ha_cc))
    `(tactic| ($tac; ha_hyp))

/-- Use a value lemma whose last premise is a folded fact, given the fact's chain. -/
macro "fact_use " t:term " at " "[" ws:term,* "]" " with " "[" cs:term,* "]" : tactic => `(tactic| (
  ha_inst $t at [$ws,*]
  (try simp only [SbD, ShD]); (try wb_simp); (try ha_simp)
  repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_)
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ex_chain [$cs,*])) ?_))

/-! Flat versions (the substitution fact as its pair chain). -/

set_option maxHeartbeats 40000000 in
theorem sbv_ltF : [] ⊢ₕ (∀ₕ k u j m t r s3 s2 s1 y, fEq (tAdd j (tS m)) k →ₕ fPF (tN 0) j t →ₕ
    fPF u r s3 →ₕ fPF t s3 s2 →ₕ fPF k s2 s1 →ₕ fPF (tN 1) s1 y →ₕ fDerRd y →ₕ fEq r t) 0 := by
  wb_simp; ha_intros
  fact_use sbv_lt at [var 9, var 8, var 7, var 6, var 5, var 4] with [var 3, var 2, var 1, var 0]
  ha_hyp

set_option maxHeartbeats 40000000 in
theorem sbv_eqF : [] ⊢ₕ (∀ₕ k u t r q3 q2 q1 z s3 s2 s1 y, fPF u u q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ fPF (tN 0) k t →ₕ fPF u r s3 →ₕ fPF t s3 s2 →ₕ fPF k s2 s1 →ₕ fPF (tN 1) s1 y →ₕ fDerRd y →ₕ fEq r u) 0 := by
  wb_simp; ha_intros
  fact_use sbv_eq at [var 11, var 10, var 9, var 8, var 7, var 6, var 5, var 4] with [var 3, var 2, var 1, var 0]
  ha_hyp

set_option maxHeartbeats 40000000 in
theorem sbv_gtF : [] ⊢ₕ (∀ₕ k u j m t t' r s3 s2 s1 y, fEq (tAdd k (tS m)) j →ₕ fPF (tN 0) j t →ₕ
    fPF (tN 0) (tAdd k m) t' →ₕ fPF u r s3 →ₕ fPF t s3 s2 →ₕ fPF k s2 s1 →ₕ fPF (tN 1) s1 y →ₕ fDerRd y →ₕ fEq r t') 0 := by
  wb_simp; ha_intros
  fact_use sbv_gt at [var 10, var 9, var 8, var 7, var 6, var 5, var 4] with [var 3, var 2, var 1, var 0]
  ha_hyp

set_option maxHeartbeats 40000000 in
theorem sbv_clF : [] ⊢ₕ (∀ₕ k u t r q3 q2 q1 z s3 s2 s1 y, fPF t t q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ fPF u r s3 →ₕ fPF t s3 s2 →ₕ fPF k s2 s1 →ₕ fPF (tN 1) s1 y →ₕ fDerRd y →ₕ fEq r t) 0 := by
  wb_simp; ha_intros
  fact_use sbv_cl at [var 11, var 10, var 9, var 8, var 7, var 6, var 5, var 4] with [var 3, var 2, var 1, var 0]
  ha_hyp

set_option maxHeartbeats 40000000 in
theorem shv_clF : [] ⊢ₕ (∀ₕ k w c q3 q2 q1 z s3 s2 s1 y, fPF w w q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ fPF w c s3 →ₕ fPF k s3 s2 →ₕ fPF (tN 0) s2 s1 →ₕ fPF (tN 0) s1 y →ₕ fDerRd y →ₕ
    fEq c w) 0 := by
  wb_simp; ha_intros
  fact_use shv_cl at [var 10, var 9, var 8, var 7, var 6, var 5, var 4] with [var 3, var 2, var 1, var 0]
  ha_hyp

/-- Substitution lemma, of a substitution fact `x = sb(k, t, w, c)`. -/
def lslP : HA.Formula :=
  (∀ₕ k t w c p3 p2 p1, fPF w c p3 →ₕ fPF t p3 p2 →ₕ fPF k p2 p1 →ₕ fPF (tN 1) p1 (lv 0) →ₕ
    ∀ₕ u a b d,
    ∀ₕ e3 e2 e1 ez, fPF w w e3 →ₕ fPF (tN 1) e3 e2 →ₕ fPF (tN 0) e2 e1 →ₕ fPF (tN 0) e1 ez →ₕ fDerRd ez →ₕ
    ∀ₕ f3 f2 f1 fz, fPF u u f3 →ₕ fPF (tN 1) f3 f2 →ₕ fPF (tN 0) f2 f1 →ₕ fPF (tN 0) f1 fz →ₕ fDerRd fz →ₕ
    ∀ₕ g3 g2 g1 gy, fPF u d g3 →ₕ fPF c g3 g2 →ₕ fPF k g2 g1 →ₕ fPF (tN 1) g1 gy →ₕ fDerRd gy →ₕ
    ∀ₕ h3 h2 h1 hy, fPF w b h3 →ₕ fPF a h3 h2 →ₕ fPF k h2 h1 →ₕ fPF (tN 1) h1 hy →ₕ fDerRd hy →ₕ
    ∀ₕ i3 i2 i1 iy, fPF u a i3 →ₕ fPF t i3 i2 →ₕ fPF (tS k) i2 i1 →ₕ fPF (tN 1) i1 iy →ₕ fDerRd iy →ₕ
    b =ₕ d) 1

set_option maxHeartbeats 400000000 in
theorem lsl_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ lslP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    lslP.pat (.var 0))))) := by
  simp only [lslP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · -- variable below
    refine Proves.cut (φ := var 9 ≐ var 40) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 7) (succ (succ (var 0))) ≐ succ (var 40)) (by ha_ring) ?_
    c_use sbv_ltF at [succ (var 40), var 33, var 7, succ (var 0), var 39, var 32, var 13, var 12, var 11, var 10]
    c_use sbv_ltF at [var 40, var 38, var 7, var 0, var 32, var 31, var 17, var 16, var 15, var 14]
    c_use sbv_ltF at [var 40, var 33, var 7, var 0, var 37, var 30, var 21, var 20, var 19, var 18]
    ha_cc
  · -- the variable itself
    s_ihk 0 [var 0]
    dis_cc
    c_use shv_clF at [var 11, var 10, var 9, var 31, var 30, var 29, var 28, var 3, var 2, var 1, var 0]
    refine Proves.cut (φ := add (var 42) (succ zero) ≐ succ (var 42)) (by ha_ring) ?_
    c_use sbv_ltF at [succ (var 42), var 35, var 42, zero, var 41, var 34, var 15, var 14, var 13, var 12]
    c_use sbv_eqF at [var 42, var 40, var 34, var 33, var 31, var 30, var 29, var 28, var 19, var 18, var 17, var 16]
    c_use sbv_clF at [var 42, var 35, var 39, var 32, var 31, var 30, var 29, var 28, var 23, var 22, var 21, var 20]
    ha_cc
  · -- variable above
    ha_get zs := zero_or_succ.inst1 (var 6)
    refine Proves.orE zs.ofNil ?_ ?_
    · refine Proves.cut (φ := var 8 ≐ var 39) (by ha_cc) ?_
      refine Proves.cut (φ := succ (add (var 8) (var 6)) ≐ succ (var 39)) (by ha_ring) ?_
      refine Proves.cut (φ := add (var 8) (var 6) ≐ var 39) (by ha_ring) ?_
      c_use sbv_eqF at [succ (var 39), var 32, var 38, var 31, var 24, var 23, var 22, var 21, var 12, var 11, var 10, var 9]
      c_use sbv_clF at [var 39, var 37, var 31, var 30, var 24, var 23, var 22, var 21, var 16, var 15, var 14, var 13]
      c_use sbv_eqF at [var 39, var 32, var 36, var 29, var 24, var 23, var 22, var 21, var 20, var 19, var 18, var 17]
      ha_cc
    · refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
      refine Proves.cut (Proves.pair_ex zero (add (succ (var 40)) (var 0))) ?_; apply Proves.exL; try ha_simp
      refine Proves.cut (Proves.pair_ex zero (add (var 41) (var 1))) ?_; apply Proves.exL; try ha_simp
      refine Proves.cut (φ := var 11 ≐ var 42) (by ha_cc) ?_
      refine Proves.cut (φ := add (succ (var 42)) (succ (var 2)) ≐ succ (add (var 11) (var 9))) (by ha_ring) ?_
      refine Proves.cut (φ := add (var 42) (succ (var 2)) ≐ add (succ (var 42)) (var 2)) (by ha_ring) ?_
      refine Proves.cut (φ := add (var 42) (succ (var 2)) ≐ add (var 11) (var 9)) (by ha_ring) ?_
      c_use sbv_gtF at [succ (var 42), var 35, succ (add (var 11) (var 9)), var 2, var 41, var 1, var 34, var 15, var 14, var 13, var 12]
      c_use sbv_gtF at [var 42, var 40, add (succ (var 42)) (var 2), var 2, var 34, var 0, var 33, var 19, var 18, var 17, var 16]
      c_use sbv_gtF at [var 42, var 35, add (var 11) (var 9), var 2, var 39, var 0, var 32, var 23, var 22, var 21, var 20]
      ha_cc
  all_goals (inv_sb_end 30; all_goals first | ha_cc | skip)
  all_goals (inv_sb_end 25; all_goals first | ha_cc | skip)
  all_goals (inv_sb_end 20; all_goals first | ha_cc | skip)
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 1 [var 20]
    dis_cc
    s_ihk 2 [var 40]
    dis_cc
    s_ihk 4 [var 60]
    inst_front [succ (var 76), var 74, var 73, var 72, var 63, var 62, var 61]
    dis_cc
    inst_front [var 100, var 52, var 32, var 12]
    dis_cc
    inst_front [var 96, var 95, var 94, var 93]
    dis_cc
    inst_front [var 92, var 91, var 90, var 89]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 23, var 22, var 21, var 20]
    dis_cc
    inst_front [var 43, var 42, var 41, var 40]
    dis_cc
    ha_cc
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 1 [var 18]
    dis_cc
    s_ihk 2 [var 36]
    dis_cc
    s_ihk 4 [var 54]
    inst_front [var 67, var 66, var 65, var 64, var 57, var 56, var 55]
    dis_cc
    inst_front [var 92, var 46, var 28, var 10]
    dis_cc
    inst_front [var 88, var 87, var 86, var 85]
    dis_cc
    inst_front [var 84, var 83, var 82, var 81]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 21, var 20, var 19, var 18]
    dis_cc
    inst_front [var 39, var 38, var 37, var 36]
    dis_cc
    ha_cc
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 1 [var 18]
    dis_cc
    s_ihk 2 [var 36]
    dis_cc
    s_ihk 4 [var 54]
    inst_front [var 67, var 66, var 65, var 64, var 57, var 56, var 55]
    dis_cc
    inst_front [var 92, var 46, var 28, var 10]
    dis_cc
    inst_front [var 88, var 87, var 86, var 85]
    dis_cc
    inst_front [var 84, var 83, var 82, var 81]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 21, var 20, var 19, var 18]
    dis_cc
    inst_front [var 39, var 38, var 37, var 36]
    dis_cc
    ha_cc
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 1 [var 18]
    dis_cc
    s_ihk 2 [var 36]
    dis_cc
    s_ihk 4 [var 54]
    inst_front [var 67, var 66, var 65, var 64, var 57, var 56, var 55]
    dis_cc
    inst_front [var 92, var 46, var 28, var 10]
    dis_cc
    inst_front [var 88, var 87, var 86, var 85]
    dis_cc
    inst_front [var 84, var 83, var 82, var 81]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 21, var 20, var 19, var 18]
    dis_cc
    inst_front [var 39, var 38, var 37, var 36]
    dis_cc
    ha_cc
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 0 [var 4]
    dis_cc
    s_ihk 1 [var 26]
    dis_cc
    s_ihk 1 [var 30]
    dis_cc
    s_ihk 2 [var 52]
    dis_cc
    s_ihk 2 [var 56]
    dis_cc
    s_ihk 4 [var 78]
    inst_front [var 99, var 97, var 96, var 94, var 81, var 80, var 79]
    dis_cc
    inst_front [var 124, var 68, var 42, var 16]
    dis_cc
    inst_front [var 120, var 119, var 118, var 117]
    dis_cc
    inst_front [var 116, var 115, var 114, var 113]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 29, var 28, var 27, var 26]
    dis_cc
    inst_front [var 55, var 54, var 53, var 52]
    dis_cc
    s_ihk 4 [var 82]
    inst_front [var 99, var 98, var 96, var 95, var 85, var 84, var 83]
    dis_cc
    inst_front [var 124, var 69, var 43, var 17]
    dis_cc
    inst_front [var 120, var 119, var 118, var 117]
    dis_cc
    inst_front [var 116, var 115, var 114, var 113]
    dis_cc
    inst_front [var 7, var 6, var 5, var 4]
    dis_cc
    inst_front [var 33, var 32, var 31, var 30]
    dis_cc
    inst_front [var 59, var 58, var 57, var 56]
    dis_cc
    ha_cc
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 0 [var 4]
    dis_cc
    s_ihk 1 [var 26]
    dis_cc
    s_ihk 1 [var 30]
    dis_cc
    s_ihk 2 [var 52]
    dis_cc
    s_ihk 2 [var 56]
    dis_cc
    s_ihk 4 [var 78]
    inst_front [var 99, var 97, var 96, var 94, var 81, var 80, var 79]
    dis_cc
    inst_front [var 124, var 68, var 42, var 16]
    dis_cc
    inst_front [var 120, var 119, var 118, var 117]
    dis_cc
    inst_front [var 116, var 115, var 114, var 113]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 29, var 28, var 27, var 26]
    dis_cc
    inst_front [var 55, var 54, var 53, var 52]
    dis_cc
    s_ihk 4 [var 82]
    inst_front [var 99, var 98, var 96, var 95, var 85, var 84, var 83]
    dis_cc
    inst_front [var 124, var 69, var 43, var 17]
    dis_cc
    inst_front [var 120, var 119, var 118, var 117]
    dis_cc
    inst_front [var 116, var 115, var 114, var 113]
    dis_cc
    inst_front [var 7, var 6, var 5, var 4]
    dis_cc
    inst_front [var 33, var 32, var 31, var 30]
    dis_cc
    inst_front [var 59, var 58, var 57, var 56]
    dis_cc
    ha_cc
  · -- constructor
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 0 [var 4]
    dis_cc
    s_ihk 0 [var 8]
    dis_cc
    s_ihk 1 [var 33]
    dis_cc
    s_ihk 1 [var 37]
    dis_cc
    s_ihk 1 [var 41]
    dis_cc
    s_ihk 2 [var 66]
    dis_cc
    s_ihk 2 [var 70]
    dis_cc
    s_ihk 2 [var 74]
    dis_cc
    s_ihk 4 [var 99]
    inst_front [var 128, var 125, var 124, var 121, var 102, var 101, var 100]
    dis_cc
    inst_front [var 152, var 88, var 55, var 22]
    dis_cc
    inst_front [var 148, var 147, var 146, var 145]
    dis_cc
    inst_front [var 144, var 143, var 142, var 141]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    inst_front [var 36, var 35, var 34, var 33]
    dis_cc
    inst_front [var 69, var 68, var 67, var 66]
    dis_cc
    s_ihk 4 [var 103]
    inst_front [var 128, var 126, var 124, var 122, var 106, var 105, var 104]
    dis_cc
    inst_front [var 152, var 89, var 56, var 23]
    dis_cc
    inst_front [var 148, var 147, var 146, var 145]
    dis_cc
    inst_front [var 144, var 143, var 142, var 141]
    dis_cc
    inst_front [var 7, var 6, var 5, var 4]
    dis_cc
    inst_front [var 40, var 39, var 38, var 37]
    dis_cc
    inst_front [var 73, var 72, var 71, var 70]
    dis_cc
    s_ihk 4 [var 107]
    inst_front [var 128, var 127, var 124, var 123, var 110, var 109, var 108]
    dis_cc
    inst_front [var 152, var 90, var 57, var 24]
    dis_cc
    inst_front [var 148, var 147, var 146, var 145]
    dis_cc
    inst_front [var 144, var 143, var 142, var 141]
    dis_cc
    inst_front [var 11, var 10, var 9, var 8]
    dis_cc
    inst_front [var 44, var 43, var 42, var 41]
    dis_cc
    inst_front [var 77, var 76, var 75, var 74]
    dis_cc
    ha_cc
/-- **Substitution lemma** (closed `u`, `w`): `t[k+1 := u][k := w] = t[k := w][k := u]`. -/
theorem lsl : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ lslP.pat (.var 0)) :=
  HA.der_ind JustRed lslP lsl_step

set_option maxHeartbeats 400000000 in
theorem d_FFacts4_Lsl : [] ⊢ₕ F_FFacts4_Lsl := by
  simp only [F_FFacts4_Lsl]; d_norm; ha_intros; ha_split
  ha_inst lsl at [var 16]
  simp only [lslP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 30, var 28, var 25, var 19, var 18, var 17]
  dis_cc
  inst_front [var 29, var 27, var 26, var 24]
  dis_cc
  inst_front [var 3, var 2, var 1, var 0]
  dis_cc
  inst_front [var 7, var 6, var 5, var 4]
  dis_cc
  inst_front [var 23, var 22, var 21, var 20]
  dis_cc
  inst_front [var 15, var 14, var 13, var 12]
  dis_cc
  inst_front [var 11, var 10, var 9, var 8]
  dis_cc
  ha_cc

end PC
