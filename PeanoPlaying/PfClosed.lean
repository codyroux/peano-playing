import PeanoPlaying.PfD4

/-!
# Closed terms

`shId`: if `Sh(c0, 1, t, t)` (the variables of `t` are below `c0`), then shifting
`t` at any cutoff `c ≥ c0`, by any amount, gives `t`. In particular a closed term
(`Closed(u) = Sh(0, 1, u, u)`) is unchanged by every shift.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- A variable below the cutoff is not shifted. -/
theorem sh_var_lt : [] ⊢ₕ (∀ₕ c d j k t, fEq (tAdd j (tS k)) c →ₕ fPF (tN 0) j t →ₕ
    buildF (shP (pv c) (pv d) (pv t) (pv t)) fDerRd) 0 := by
  wb_simp; ha_intros
  ha_build mono_JustRed
  all_goals (
    repeat (first | apply HA.Proves.allI | apply HA.Proves.impI)
    try ha_simp
    unfold_red
    apply Proves.orI₁)
  refine Proves.exI (t := var 11) ?_; ha_simp
  refine Proves.exI (t := var 10) ?_; ha_simp
  refine Proves.exI (t := var 9) ?_; ha_simp
  apply Proves.andI
  · ha_auto
  · refine Proves.exI (t := var 8) ?_; ha_simp; ha_cc
/-- If `x = sh(c0, 1, t, t)` (the variables of `t` are below `c0`), shifting `t` at any cutoff
`c = c0 + n` by any `d` changes nothing. -/
def shIdP : HA.Formula :=
  (∀ₕ c0 t p3 p2 p1, fPF t t p3 →ₕ fPF (tN 1) p3 p2 →ₕ fPF c0 p2 p1 →ₕ fPF (tN 0) p1 (lv 0) →ₕ
    ∀ₕ n c d, c =ₕ tAdd c0 n →ₕ buildF (shP (pv c) (pv d) (pv t) (pv t)) fDerRd) 1

set_option maxHeartbeats 400000000 in
theorem shId_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ shIdP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    shIdP.pat (.var 0))))) := by
  simp only [shIdP, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · -- variable below the cutoff
    refine Proves.cut (φ := var 9 ≐ var 17) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 7) (succ (add (var 0) (var 12))) ≐ var 11) (by ha_ring) ?_
    c_use sh_var_lt at [var 11, var 10, var 7, add (var 0) (var 12), var 16]
    ha_hyp
  · -- variable above the cutoff: impossible (`t = r`)
    refine Proves.cut (φ := add (add (var 8) (var 6)) (var 7) ≐ add (var 8) (var 6)) (by ha_cc) ?_
    refine Proves.cut (φ := var 7 ≐ succ zero) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 8) (var 6) ≐ succ (add (var 8) (var 6))) (by ha_ring) ?_
    exact Proves.lt_ne (Proves.lt_self_succ _) (Proves.hyp List.mem_cons_self)
  · -- lam
    refine Proves.cut (φ := var 16 ≐ var 24) (by ha_cc) ?_
    refine Proves.cut (φ := succ (var 18) ≐ add (succ (var 16)) (var 19)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [succ (var 16), var 13, var 3, var 2, var 1]
    dis_cc
    inst_front [var 19, succ (var 18), var 17]
    dis_cc
    ha_split
    intro_red
  · -- zero
    intro_red
  · -- unary (4)
    refine Proves.cut (φ := var 13 ≐ var 22) (by ha_cc) ?_
    refine Proves.cut (φ := var 16 ≐ add (var 13) (var 17)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [var 13, var 11, var 3, var 2, var 1]
    dis_cc
    inst_front [var 17, var 16, var 15]
    dis_cc
    ha_split
    intro_red
  · -- unary (7)
    refine Proves.cut (φ := var 13 ≐ var 22) (by ha_cc) ?_
    refine Proves.cut (φ := var 16 ≐ add (var 13) (var 17)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [var 13, var 11, var 3, var 2, var 1]
    dis_cc
    inst_front [var 17, var 16, var 15]
    dis_cc
    ha_split
    intro_red
  · -- unary (8)
    refine Proves.cut (φ := var 13 ≐ var 22) (by ha_cc) ?_
    refine Proves.cut (φ := var 16 ≐ add (var 13) (var 17)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [var 13, var 11, var 3, var 2, var 1]
    dis_cc
    inst_front [var 17, var 16, var 15]
    dis_cc
    ha_split
    intro_red
  · -- binary (1)
    refine Proves.cut (φ := var 21 ≐ var 30) (by ha_cc) ?_
    refine Proves.cut (φ := var 24 ≐ add (var 21) (var 25)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [var 21, var 18, var 3, var 2, var 1]
    dis_cc
    inst_front [var 25, var 24, var 23]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 21, var 19, var 7, var 6, var 5]
    dis_cc
    inst_front [var 25, var 24, var 23]
    dis_cc
    ha_split
    intro_red
  · -- binary (6)
    refine Proves.cut (φ := var 21 ≐ var 30) (by ha_cc) ?_
    refine Proves.cut (φ := var 24 ≐ add (var 21) (var 25)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [var 21, var 18, var 3, var 2, var 1]
    dis_cc
    inst_front [var 25, var 24, var 23]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 21, var 19, var 7, var 6, var 5]
    dis_cc
    inst_front [var 25, var 24, var 23]
    dis_cc
    ha_split
    intro_red
  · -- rect
    refine Proves.cut (φ := var 29 ≐ var 37) (by ha_cc) ?_
    refine Proves.cut (φ := var 31 ≐ add (var 29) (var 32)) (by ha_ring) ?_
    s_ihk 1 [var 0]
    inst_front [var 29, var 25, var 3, var 2, var 1]
    dis_cc
    inst_front [var 32, var 31, var 30]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 29, var 26, var 7, var 6, var 5]
    dis_cc
    inst_front [var 32, var 31, var 30]
    dis_cc
    s_ihk 1 [var 8]
    inst_front [var 29, var 27, var 11, var 10, var 9]
    dis_cc
    inst_front [var 32, var 31, var 30]
    dis_cc
    ha_split
    intro_red
/-- **Shifting a term at a cutoff above its variables changes nothing.** -/
theorem shId : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ shIdP.pat (.var 0)) :=
  HA.der_ind JustRed shIdP shId_step

end PC
