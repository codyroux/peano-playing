import PeanoPlaying.PfD3

/-!
# Stage D, part 4: substituting into variables

`sh0`: shifting by `0` is the identity; `VarS` (`LvS`) and `Var0` (`Lv0`) of
`FFacts3`, by inversion (`inv_sb`).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000 in
theorem d_FFacts3_LvS : [] ⊢ₕ F_FFacts3_LvS := by
  simp only [F_FFacts3_LvS]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  refine Proves.cut (φ := add (var 7) (succ (var 0)) ≐ succ (add (var 7) (var 0))) (by ha_ring) ?_
  ha_cc
/-- Shifting by `0` is the identity, of a reduction fact `x`. -/
def sh0P : HA.Formula :=
  (∀ₕ c t r p3 p2 p1, fPF t r p3 →ₕ fPF (tN 0) p3 p2 →ₕ fPF c p2 p1 →ₕ fPF (tN 0) p1 (lv 0) →ₕ r =ₕ t) 1

set_option maxHeartbeats 400000000 in
theorem sh0_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ sh0P.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    sh0P.pat (.var 0))))) := by
  simp only [sh0P, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  · -- above the cutoff: `(c + m) + 0 = c + m`
    refine Proves.cut (φ := var 7 ≐ zero) (by ha_cc) ?_
    refine Proves.cut (φ := add (add (var 8) (var 6)) (var 7) ≐ add (var 8) (var 6)) (by ha_ring) ?_
    ha_cc
  · -- lam
    s_ihk 1 [var 0]
    inst_front [succ (var 16), var 13, var 12, var 3, var 2, var 1]
    dis_cc
    ha_cc
  · -- unary (4)
    s_ihk 1 [var 0]
    inst_front [var 13, var 11, var 10, var 3, var 2, var 1]
    dis_cc
    ha_cc
  · -- unary (7)
    s_ihk 1 [var 0]
    inst_front [var 13, var 11, var 10, var 3, var 2, var 1]
    dis_cc
    ha_cc
  · -- unary (8)
    s_ihk 1 [var 0]
    inst_front [var 13, var 11, var 10, var 3, var 2, var 1]
    dis_cc
    ha_cc
  · -- binary (1)
    s_ihk 1 [var 0]
    inst_front [var 21, var 18, var 16, var 3, var 2, var 1]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 21, var 19, var 17, var 7, var 6, var 5]
    dis_cc
    ha_cc
  · -- binary (6)
    s_ihk 1 [var 0]
    inst_front [var 21, var 18, var 16, var 3, var 2, var 1]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 21, var 19, var 17, var 7, var 6, var 5]
    dis_cc
    ha_cc
  · -- rect
    s_ihk 1 [var 0]
    inst_front [var 29, var 25, var 22, var 3, var 2, var 1]
    dis_cc
    s_ihk 1 [var 4]
    inst_front [var 29, var 26, var 23, var 7, var 6, var 5]
    dis_cc
    s_ihk 1 [var 8]
    inst_front [var 29, var 27, var 24, var 11, var 10, var 9]
    dis_cc
    ha_cc

/-- **Shifting by `0` is the identity.** -/
theorem sh0 : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ sh0P.pat (.var 0)) :=
  HA.der_ind JustRed sh0P sh0_step

set_option maxHeartbeats 40000000 in
theorem d_FFacts3_Lv0 : [] ⊢ₕ F_FFacts3_Lv0 := by
  simp only [F_FFacts3_Lv0]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  · -- below the index `0`: impossible
    refine Proves.cut (φ := add (var 7) (succ (var 0)) ≐ succ (add (var 7) (var 0))) (by ha_ring) ?_
    ha_cc
  · -- the variable itself: `sh(0, 0, u, a')`, so `a' = u`
    s_ihk 0 [var 0]
    ha_inst sh0 at [var 0]
    simp only [sh0P, HA.Formula.pat]; (try wbb_simp); ha_simp
    ha_mp
    inst_front [zero, var 10, var 9, var 3, var 2, var 1]
    dis_cc
    ha_cc
end PC
