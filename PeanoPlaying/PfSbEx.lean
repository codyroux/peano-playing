import PeanoPlaying.PfClosed

/-!
# Substitution of a closed term has a result

`sbEx`: if `x` is a shift fact `sh(c, d, t, r)` (so `t` is a term), then for every
index `k` and closed `u` there is `y` with `Sb(k, t, u, y)`. Proved by induction
over the derivation of `x`, with one witness lemma per substitution rule.
-/
namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000

/-- `Sb(k, t, u, r)`: `r` is `t` with index `k` replaced by `u`. -/
@[simp] def SbD (k t u r : PT) : F := buildF (sbP k t u r) fDerRd
/-- `sh(c, d, t, r)`. -/
@[simp] def ShD (c d t r : PT) : F := buildF (shP c d t r) fDerRd

/-- `c_use`, unfolding `SbD` / `ShD`. -/
macro "cs_use " t:term " at " "[" ws:term,* "]" : tactic => `(tactic| (
  ha_inst $t at [$ws,*]
  (try simp only [SbD, ShD]); (try wb_simp); (try ha_simp)
  repeat (first | ha_mp | refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_cc)) ?_)))

set_option maxHeartbeats 4000000 in
theorem sb_var_eq : [] ⊢ₕ (∀ₕ k u r t, ShD (pn 0) (pv k) (pv u) (pv r) →ₕ fPF (tN 0) k t →ₕ
    SbD (pv k) (pv t) (pv u) (pv r)) 0 := by
  simp only [SbD, ShD]; wb_simp; ha_intros; ha_split; intro_red

set_option maxHeartbeats 4000000 in
theorem sb_zero : [] ⊢ₕ (∀ₕ k u t, fPF (tN 3) (tN 0) t →ₕ SbD (pv k) (pv t) (pv u) (pv t)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; intro_red

set_option maxHeartbeats 4000000 in
theorem sb_lam : [] ⊢ₕ (∀ₕ k T a u a' w t, SbD (ps (pv k)) (pv a) (pv u) (pv a') →ₕ fPF T a w →ₕ
    fPF (tN 2) w t →ₕ ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (var 9) (var 6)) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (Proves.pair_ex (succ (succ zero)) (var 0)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem sb_var_lt : [] ⊢ₕ (∀ₕ k u j m t, fEq (tAdd j (tS m)) k →ₕ fPF (tN 0) j t →ₕ
    SbD (pv k) (pv t) (pv u) (pv t)) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  ha_build mono_JustRed
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_red
    iterate 7 apply Proves.orI₂
    apply Proves.orI₁)
  refine Proves.exI (t := var 11) ?_; try ha_simp
  refine Proves.exI (t := var 10) ?_; try ha_simp
  refine Proves.exI (t := var 9) ?_; try ha_simp
  apply Proves.andI
  · ha_search2
  · refine Proves.exI (t := var 8) ?_; try ha_simp
    ha_cc

set_option maxHeartbeats 4000000 in
theorem sb_var_gt : [] ⊢ₕ (∀ₕ k u j m t, fEq (tAdd k (tS m)) j →ₕ fPF (tN 0) j t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  refine Proves.cut (Proves.pair_ex zero (add (var 4) (var 1))) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (φ := var 3 ≐ succ (add (var 5) (var 2))) (by ha_ring) ?_
  refine Proves.exI (t := var 0) ?_; try ha_simp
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

set_option maxHeartbeats 4000000 in
theorem closed_sh : [] ⊢ₕ (∀ₕ k u, ShD (pn 0) (pn 1) (pv u) (pv u) →ₕ ShD (pn 0) (pv k) (pv u) (pv u)) 0 := by
  simp only [ShD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (φ := zero ≐ add zero zero) (by ha_ring) ?_
  c_use shId at [var 0]
  simp only [shIdP, HA.Formula.pat]; wb_simp; ha_simp
  inst_front [zero, var 4, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, zero, var 5]
  dis_cc
  ha_hyp

set_option maxHeartbeats 4000000 in
theorem sb_var : [] ⊢ₕ (∀ₕ k u j t, ShD (pn 0) (pn 1) (pv u) (pv u) →ₕ fPF (tN 0) j t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD, ShD]; wb_simp; ha_intros
  ha_get tr := (trichotomy.inst1 (var 1)).inst1 (var 3)
  refine Proves.orE tr.ofNil ?_ ?_
  · simp only [Formula.lt]
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    cs_use sb_var_lt at [var 4, var 3, var 2, var 0, var 1]
    refine Proves.exI (t := var 1) ?_; try ha_simp
    ha_hyp
  refine Proves.orE (Proves.hyp List.mem_cons_self) ?_ ?_
  · cs_use closed_sh at [var 3, var 2]
    cs_use sb_var_eq at [var 3, var 2, var 2, var 0]
    refine Proves.exI (t := var 2) ?_; try ha_simp
    ha_hyp
  · simp only [Formula.lt]
    refine Proves.exE (Proves.hyp List.mem_cons_self) ?_; ha_simp
    cs_use sb_var_gt at [var 4, var 3, var 2, var 0, var 1]
    ha_hyp

set_option maxHeartbeats 4000000 in
theorem sb_varF : [] ⊢ₕ (∀ₕ k u j t q3 q2 q1 z, fPF u u q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ
    fPF (tN 0) q1 z →ₕ fDerRd z →ₕ fPF (tN 0) j t →ₕ ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros
  ha_inst sb_var at [var 7, var 6, var 5, var 4]
  (try simp only [SbD, ShD]); (try wb_simp); (try ha_simp)
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_auto)) ?_
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) (by ha_hyp)) ?_
  ha_hyp

set_option maxHeartbeats 4000000 in
theorem sb_lamE : [] ⊢ₕ (∀ₕ k T a u w t, (∃ₕ a', SbD (ps (pv k)) (pv a) (pv u) (pv a')) →ₕ fPF T a w →ₕ
    fPF (tN 2) w t →ₕ ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (var 9) (var 4)) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (Proves.pair_ex (succ (succ zero)) (var 0)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem sb_un4 : [] ⊢ₕ (∀ₕ k a u t, (∃ₕ a', SbD (pv k) (pv a) (pv u) (pv a')) →ₕ fPF (tN 4) a t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (succ (succ (succ (succ zero)))) (var 4)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem sb_un7 : [] ⊢ₕ (∀ₕ k a u t, (∃ₕ a', SbD (pv k) (pv a) (pv u) (pv a')) →ₕ fPF (tN 7) a t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (succ (succ (succ (succ (succ (succ (succ zero))))))) (var 4)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem sb_un8 : [] ⊢ₕ (∀ₕ k a u t, (∃ₕ a', SbD (pv k) (pv a) (pv u) (pv a')) →ₕ fPF (tN 8) a t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (succ (succ (succ (succ (succ (succ (succ (succ zero)))))))) (var 4)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem sb_bin1 : [] ⊢ₕ (∀ₕ k a b u w t, (∃ₕ a', SbD (pv k) (pv a) (pv u) (pv a')) →ₕ
    (∃ₕ b', SbD (pv k) (pv b) (pv u) (pv b')) →ₕ fPF a b w →ₕ fPF (tN 1) w t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (var 4) (var 9)) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (Proves.pair_ex (succ zero) (var 0)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 4000000 in
theorem sb_bin6 : [] ⊢ₕ (∀ₕ k a b u w t, (∃ₕ a', SbD (pv k) (pv a) (pv u) (pv a')) →ₕ
    (∃ₕ b', SbD (pv k) (pv b) (pv u) (pv b')) →ₕ fPF a b w →ₕ fPF (tN 6) w t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (var 4) (var 9)) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (Proves.pair_ex (succ (succ (succ (succ (succ (succ zero)))))) (var 0)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

set_option maxHeartbeats 40000000 in
theorem sb_rect : [] ⊢ₕ (∀ₕ k z f a u p2 p1 t, (∃ₕ z', SbD (pv k) (pv z) (pv u) (pv z')) →ₕ
    (∃ₕ f', SbD (pv k) (pv f) (pv u) (pv f')) →ₕ (∃ₕ a', SbD (pv k) (pv a) (pv u) (pv a')) →ₕ
    fPF f a p2 →ₕ fPF z p2 p1 →ₕ fPF (tN 5) p1 t →ₕ
    ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 0 := by
  simp only [SbD]; wb_simp; ha_intros; ha_split
  refine Proves.cut (Proves.pair_ex (var 9) (var 14)) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (Proves.pair_ex (var 5) (var 0)) ?_; apply Proves.exL; try ha_simp
  refine Proves.cut (Proves.pair_ex (succ (succ (succ (succ (succ zero))))) (var 0)) ?_; apply Proves.exL; try ha_simp
  refine Proves.exI (t := var 0) ?_; try ha_simp
  intro_red

/-- Substitution into the input of a shift fact (a term), of a closed `u`, has a result. -/
def sbExP : HA.Formula :=
  (∀ₕ c d t r p3 p2 p1, fPF t r p3 →ₕ fPF d p3 p2 →ₕ fPF c p2 p1 →ₕ fPF (tN 0) p1 (lv 0) →ₕ
    ∀ₕ k u q3 q2 q1 z, fPF u u q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ fPF (tN 0) q1 z →ₕ
      fDerRd z →ₕ ∃ₕ y, SbD (pv k) (pv t) (pv u) (pv y)) 1

set_option maxHeartbeats 400000000 in
theorem sbEx_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ sbExP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    sbExP.pat (.var 0))))) := by
  simp only [sbExP, SbD, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · -- variable below
    cs_use sb_varF at [var 15, var 14, var 7, var 20, var 13, var 12, var 11, var 10]
    ha_hyp
  · -- variable above
    cs_use sb_varF at [var 14, var 13, add (var 8) (var 6), var 19, var 12, var 11, var 10, var 9]
    ha_hyp
  · -- lam
    s_ihk 1 [var 0]
    inst_front [succ (var 16), var 15, var 13, var 12, var 3, var 2, var 1]
    dis_cc
    inst_front [succ (var 22), var 21, var 20, var 19, var 18, var 17]
    dis_cc
    cs_use sb_lamE at [var 22, var 14, var 13, var 21, var 11, var 27]
    ha_hyp
  · -- zero
    cs_use sb_zero at [var 13, var 12, var 18]
    refine Proves.exI (t := var 18) ?_; try ha_simp
    ha_hyp
  · -- unary (4)
    s_ihk 1 [var 0]
    inst_front [var 13, var 12, var 11, var 10, var 3, var 2, var 1]
    dis_cc
    inst_front [var 20, var 19, var 18, var 17, var 16, var 15]
    dis_cc
    cs_use sb_un4 at [var 20, var 11, var 19, var 25]
    ha_hyp
  · -- unary (7)
    s_ihk 1 [var 0]
    inst_front [var 13, var 12, var 11, var 10, var 3, var 2, var 1]
    dis_cc
    inst_front [var 20, var 19, var 18, var 17, var 16, var 15]
    dis_cc
    cs_use sb_un7 at [var 20, var 11, var 19, var 25]
    ha_hyp
  · -- unary (8)
    s_ihk 1 [var 0]
    inst_front [var 13, var 12, var 11, var 10, var 3, var 2, var 1]
    dis_cc
    inst_front [var 20, var 19, var 18, var 17, var 16, var 15]
    dis_cc
    cs_use sb_un8 at [var 20, var 11, var 19, var 25]
    ha_hyp
  · -- binary (1)
    s_ihk 1 [var 0]
    inst_front [var 21, var 20, var 18, var 16, var 3, var 2, var 1]
    dis_cc
    inst_front [var 28, var 27, var 26, var 25, var 24, var 23]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 21, var 20, var 19, var 17, var 7, var 6, var 5]
    dis_cc
    inst_front [var 28, var 27, var 26, var 25, var 24, var 23]
    dis_cc
    cs_use sb_bin1 at [var 28, var 19, var 18, var 27, var 15, var 33]
    ha_hyp
  · -- binary (6)
    s_ihk 1 [var 0]
    inst_front [var 21, var 20, var 18, var 16, var 3, var 2, var 1]
    dis_cc
    inst_front [var 28, var 27, var 26, var 25, var 24, var 23]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 21, var 20, var 19, var 17, var 7, var 6, var 5]
    dis_cc
    inst_front [var 28, var 27, var 26, var 25, var 24, var 23]
    dis_cc
    cs_use sb_bin6 at [var 28, var 19, var 18, var 27, var 15, var 33]
    ha_hyp
  · -- rect
    s_ihk 1 [var 0]
    inst_front [var 29, var 28, var 25, var 22, var 3, var 2, var 1]
    dis_cc
    inst_front [var 35, var 34, var 33, var 32, var 31, var 30]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 29, var 28, var 26, var 23, var 7, var 6, var 5]
    dis_cc
    inst_front [var 35, var 34, var 33, var 32, var 31, var 30]
    dis_cc
    s_ihk 1 [var 8]
    inst_front [var 29, var 28, var 27, var 24, var 11, var 10, var 9]
    dis_cc
    inst_front [var 35, var 34, var 33, var 32, var 31, var 30]
    dis_cc
    cs_use sb_rect at [var 35, var 27, var 26, var 25, var 34, var 21, var 20, var 40]
    ha_hyp

/-- **Substitution of a closed term into a term has a result.** -/
theorem sbEx : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ sbExP.pat (.var 0)) :=
  HA.der_ind JustRed sbExP sbEx_step
end PC
