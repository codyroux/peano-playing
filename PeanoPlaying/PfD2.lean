import PeanoPlaying.PfD1

/-!
# Stage D, part 2: the fixed lemmas proved by induction over derivations

`der_ind` (`PfDerInd.lean`) with a property `P` of a fact `x` (variable `0`); the step
unfolds the rule (`unfold_red`/`unfold_wb`), tag clashes close, and the remaining
cases are one rule application (`intro_red`) after forward chaining with the
induction hypothesis and small closed helper lemmas (`ha_chain`).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 100000

/-! ## `NormE2H` (from `wn_wb`) -/

set_option maxHeartbeats 4000000 in
theorem d_FFacts5_L2 : [] ⊢ₕ F_FFacts5_L2 := by
  simp only [F_FFacts5_L2]; d_norm; ha_intros; ha_split
  refine Proves.cut (Proves.ofNil wn_wb) ?_; (try wb_simp); (try ha_simp)
  ha_chain
  refine Proves.exI (t := var 2) ?_; ha_simp
  refine Proves.exI (t := var 7) ?_; ha_simp
  ha_auto

/-! ## Numerals are closed -/

/-- `x = num(y, m) ⊃ Closed(y)`, of a reduction fact `x`. -/
def numClP : HA.Formula :=
  (∀ₕ y m, fIsF (lv 0) (numP (pv y) (pv m)) →ₕ buildF (shP (pn 0) (pn 1) (pv y) (pv y)) fDerRd) 1

set_option maxHeartbeats 40000000 in
theorem numCl_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ numClP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    numClP.pat (.var 0))))) := by
  simp only [numClP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · intro_red
  · ha_chain
    intro_red

set_option maxHeartbeats 4000000 in
theorem d_FFacts5_Lnc : [] ⊢ₕ F_FFacts5_Lnc := by
  simp only [F_FFacts5_Lnc]; d_norm; ha_intros; ha_split
  refine Proves.cut (Proves.ofNil (HA.der_ind JustRed numClP numCl_step)) ?_
  simp only [numClP, HA.Formula.pat]; wb_simp; ha_simp
  ha_chain
  ha_auto

/-! ## One-rule helpers -/

set_option maxHeartbeats 4000000 in
/-- `a ⟶wh a1 ⊃ ⟨4, a⟩ ⟶wh ⟨4, a1⟩`. -/
theorem wh_succ : [] ⊢ₕ (∀ₕ a a1 b b1, WhH (pv a) (pv a1) →ₕ fPF (tN 4) a b →ₕ
    fPF (tN 4) a1 b1 →ₕ WhH (pv b) (pv b1)) 0 := by
  wb_simp; ha_intros; ha_split; intro_red

set_option maxHeartbeats 4000000 in
/-- `a ⟶wh a1 ⊃ wn(a1, r) ⊃ wn(a, r)`. -/
theorem wn_step : [] ⊢ₕ (∀ₕ a a1 r, WhH (pv a) (pv a1) →ₕ WnH (pv a1) (pv r) →ₕ WnH (pv a) (pv r)) 0 := by
  wb_simp; ha_intros; ha_split; intro_red

set_option maxHeartbeats 4000000 in
/-- `wn(a, a)`. -/
theorem wn_refl : [] ⊢ₕ (∀ₕ a, WnH (pv a) (pv a)) 0 := by
  wb_simp; ha_intros; ha_split; intro_red

set_option maxHeartbeats 4000000 in
/-- `y ⟶wh y1 ⊃ rect z f y ⟶wh rect z f y1`. -/
theorem wh_rect : [] ⊢ₕ (∀ₕ z f y y1 r r1, WhH (pv y) (pv y1) →ₕ fIsF r (rectP (pv z) (pv f) (pv y)) →ₕ
    fIsF r1 (rectP (pv z) (pv f) (pv y1)) →ₕ WhH (pv r) (pv r1)) 0 := by
  wb_simp; ha_intros; ha_split; intro_red

/-! ## `Red_nat` is closed under `succ` -/


/-- `s_use` for lemmas stated with the `der`-atom helpers (`WhH`, `WnH`, …). -/
macro "w_use " t:term " at " "[" ws:term,* "]" : tactic => `(tactic| (
  ha_inst $t at [$ws,*]
  (try wb_simp); (try ha_simp)
  repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_)))

set_option maxHeartbeats 4000000 in
theorem wn_succ_step : [] ⊢ₕ (∀ₕ a a1 r b s p c, fPF a a1 p →ₕ fPF (tN 2) p c →ₕ fDerRd c →ₕ
    fPF (tN 4) a b →ₕ fPF (tN 4) r s →ₕ
    (∀ₕ b1 s1, fPF (tN 4) a1 b1 →ₕ fPF (tN 4) r s1 →ₕ WnH (pv b1) (pv s1)) →ₕ WnH (pv b) (pv s)) 0 := by
  wb_simp; ha_intros
  -- c p s b r a1 a are 0 … 6
  t_pair (tg! 4) (var 5)
  refine Proves.cut (Proves.ofNil wh_succ) ?_; (try wb_simp); (try ha_simp)
  refine Proves.cut (Proves.ofNil wn_step) ?_; (try wb_simp); (try ha_simp)
  ha_split
  ha_chain
  ha_auto

/-- `x = wn(a, r) ⊃ wn(⟨4, a⟩, ⟨4, r⟩)`, of a reduction fact `x`. -/
def wnSuccP : HA.Formula :=
  (∀ₕ a r, fIsF (lv 0) (wnP (pv a) (pv r)) →ₕ ∀ₕ b s, fPF (tN 4) a b →ₕ
    fPF (tN 4) r s →ₕ WnH (pv b) (pv s)) 1

set_option maxHeartbeats 40000000 in
theorem wnSucc_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ wnSuccP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    wnSuccP.pat (.var 0))))) := by
  simp only [wnSuccP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · ha_split; intro_red
  · s_ihk 0 [var 2]
    s_ihk 1 [var 0]
    refine Proves.cut (Proves.allE (t := var 6) (Proves.allE (t := var 7) (Proves.hyp List.mem_cons_self))) ?_
    ha_simp
    refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) ?_) ?_
    · ha_auto
    w_use wn_succ_step at [var 8, var 7, var 6, var 12, var 11, var 3, var 2]
    ha_auto
set_option maxHeartbeats 4000000 in
/-- `num(v, m) ⊃ s = ⟨4, v⟩ ⊃ ∃m'. num(s, m')`. -/
theorem num_succ_ex : [] ⊢ₕ (∀ₕ v m s, buildF (numP (pv v) (pv m)) fDerRd →ₕ fPF (tN 4) v s →ₕ
    ∃ₕ m1, buildF (numP (pv s) (pv m1)) fDerRd) 0 := by
  wb_simp; ha_intros; ha_split
  refine Proves.exI (t := succ (var 3)) ?_; ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem d_FFacts_Lb4 : [] ⊢ₕ F_FFacts_Lb4 := by
  simp only [F_FFacts_Lb4]; d_norm; ha_intros; ha_split
  t_pair (tg! 4) (var 4)
  ha_inst (HA.der_ind JustRed wnSuccP wnSucc_step) at [var 3]
  simp only [wnSuccP, HA.Formula.pat]; wb_simp; ha_simp
  ha_mp
  refine Proves.cut (Proves.allE (t := var 5) (Proves.allE (t := var 8) (Proves.hyp List.mem_cons_self))) ?_
  ha_simp
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_auto)) ?_
  refine Proves.cut (Proves.allE (t := var 0) (Proves.allE (t := var 7) (Proves.hyp List.mem_cons_self))) ?_
  ha_simp
  ha_mp; ha_mp
  refine Proves.cut (Proves.ofNil num_succ_ex) ?_; (try wb_simp); (try ha_simp)
  ha_split
  ha_chain
  ha_split
  ha_auto
/-! ## `WB` is preserved under `rect z f ·` -/


/-- The `WB` rules as a separate constant, so that unfolding a rule leaves `der JustWB` atoms alone. -/
def JustWBF : HA.Formula := fOrs (wbRules (lv 0) (lv 1) (lv 2) (lv 3)) 4

theorem rule_JustWB (s t i x : HA.Tm) :
    HA.Formula.rule JustWB s t i x = JustWBF.subst (HA.ruleσ s t i x) := rfl

/-- Unfold `rule JustWB` in the goal (only the rule). -/
macro "unfold_wbr" : tactic => `(tactic| (
  simp only [rule_JustWB, JustWBF, wbRules, fEx, fAll, fAnd, fOr, fImp, fEq, fBot, tAdd, tMul, tS, tZ, tN,
    fAnds, fOrs, fPF, fEF, letPF, buildF, fIsF, fPremF, fTag, fLt, whP, pv, pn, ps, pp, lv, Nat.reduceSub,
    Nat.reduceAdd]
  ha_simp
  try simp only [HA.ruleσ]
  try ha_simp))

/-- Derive a `WB` fact by one rule. -/
macro "intro_wb" : tactic => `(tactic| (
  ha_build mono_JustWB
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_wbr
    ha_search2)))

/-- Instantiate the front hypothesis `∀x̄. φ` at the terms, one at a time (dropping the general one). -/
syntax "inst_front " "[" term,* "]" : tactic
macro_rules
  | `(tactic| inst_front [$ws,*]) => do
    let mut tac ← `(tactic| skip)
    for w in ws.getElems do
      tac ← `(tactic| ($tac; refine Proves.cut (Proves.allE (t := $w) (#h 0)) (Proves.drop2 ?_); try ha_simp))
    return tac

/-- `s_use`, discharging premises from the context modulo equalities (`ha_cc`). -/
macro "c_use " t:term " at " "[" ws:term,* "]" : tactic => `(tactic| (
  ha_inst $t at [$ws,*]
  (try wb_simp); (try ha_simp)
  repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_)))

set_option maxHeartbeats 4000000 in
/-- `y ⟶wh y1 ⊃ rect z f y ⟶wh rect z f y1`, flat. -/
theorem wh_rect_flat : [] ⊢ₕ (∀ₕ z f y y1 p2 p1 r a2 a1 r1 w c, fPF y y1 w →ₕ fPF (tN 2) w c →ₕ fDerRd c →ₕ
    fPF f y p2 →ₕ fPF z p2 p1 →ₕ fPF (tN 5) p1 r →ₕ fPF f y1 a2 →ₕ fPF z a2 a1 →ₕ fPF (tN 5) a1 r1 →ₕ
    WhH (pv r) (pv r1)) 0 := by
  wb_simp; ha_intros; intro_red

/-- `x = ⟨i, ⟨y, y'⟩⟩ ⊃ WB(i, rect z f y, rect z f y')`, of a `WB` fact `x` (flat pairs). -/
def wbcP : HA.Formula :=
  (∀ₕ i y y', fIsF (lv 0) (pp (pv i) (pp (pv y) (pv y'))) →ₕ
    ∀ₕ z f p2 p1 r q2 q1 r', fPF f y p2 →ₕ fPF z p2 p1 →ₕ fPF (tN 5) p1 r →ₕ
      fPF f y' q2 →ₕ fPF z q2 q1 →ₕ fPF (tN 5) q1 r' →ₕ WBH (pv i) (pv r) (pv r')) 1

set_option maxHeartbeats 40000000 in
theorem wbc_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustWB (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ wbcP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustWB (.var 0))) ⊃
    wbcP.pat (.var 0))))) := by
  simp only [wbcP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_wbr
  ha_split
  all_goals first | ha_cc | skip
  · intro_wb
  · t_pair (var 18) (var 7)
    t_pair (var 20) (var 0)
    t_pair (tg! 5) (var 0)
    c_use wh_rect_flat at [var 22, var 21, var 11, var 10, var 20, var 19, var 18, var 2, var 1, var 0, var 6, var 5]
    s_ihk 1 [var 3]
    inst_front [var 12, var 10, var 9]
    refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_auto)) ?_
    inst_front [var 22, var 21, var 2, var 1, var 0, var 17, var 16, var 15]
    repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_)
    c_use wb_succ at [var 12, var 18, var 0, var 15]
    ha_split
    ha_auto
set_option maxHeartbeats 4000000 in
theorem d_FFacts5_Lwc : [] ⊢ₕ F_FFacts5_Lwc := by
  simp only [F_FFacts5_Lwc]; d_norm; ha_intros; ha_split
  ha_inst (HA.der_ind JustWB wbcP wbc_step) at [var 0]
  simp only [wbcP, HA.Formula.pat]; wb_simp; ha_simp
  ha_mp
  inst_front [var 12, var 11, var 10]
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_auto)) ?_
  inst_front [var 13, var 14, var 4, var 3, var 2, var 7, var 6, var 5]
  repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_)
  ha_split
  ha_auto
/-! ## Shifting variables (`ShV0H`, `ShVSH`) -/

set_option maxHeartbeats 4000000 in
theorem d_FFacts6_Lv0 : [] ⊢ₕ F_FFacts6_Lv0 := by
  simp only [F_FFacts6_Lv0]; d_norm; ha_intros; ha_split
  ha_inst zero_add at [succ (var 2)]
  ha_simp
  refine Proves.cut (φ := add zero (succ (var 2)) ≐ var 1) (by ha_cc) ?_
  ha_build mono_JustRed
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_red
    apply Proves.orI₁)
  refine Proves.exI (t := var 8) ?_; ha_simp
  refine Proves.exI (t := succ zero) ?_; ha_simp
  refine Proves.exI (t := zero) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · refine Proves.exI (t := var 9) ?_; ha_simp; ha_cc
set_option maxHeartbeats 4000000 in
theorem d_FFacts6_LvS : [] ⊢ₕ F_FFacts6_LvS := by
  simp only [F_FFacts6_LvS]; d_norm; ha_intros; ha_split
  ha_inv
  ha_split
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · -- below the cutoff: `j < c`, so `S j < S c`
    refine Proves.cut (φ := var 7 ≐ var 20) (by ha_cc) ?_
    refine Proves.cut (φ := var 9 ≐ var 22) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 19) (succ (var 0)) ≐ var 21) (by ha_ring) ?_
    ha_build mono_JustRed
    all_goals (
      repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
      try ha_simp
      unfold_red
      apply Proves.orI₁)
    refine Proves.exI (t := var 28) ?_; ha_simp
    refine Proves.exI (t := succ zero) ?_; ha_simp
    refine Proves.exI (t := var 26) ?_; ha_simp
    apply Proves.andI
    · ha_auto
    · refine Proves.exI (t := var 7) ?_; ha_simp; ha_cc
  · -- above the cutoff: `c + m = S (c + m)`, impossible
    refine Proves.cut (φ := add (add (var 8) (var 6)) (var 7) ≐ add (var 8) (var 6)) (by ha_cc) ?_
    refine Proves.cut (φ := var 7 ≐ succ zero) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 8) (var 6) ≐ succ (add (var 8) (var 6))) (by ha_ring) ?_
    exact Proves.lt_ne (Proves.lt_self_succ _) (Proves.hyp List.mem_cons_self)
end PC
