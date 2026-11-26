import PeanoPlaying.PfFunSb

/-!
# Stage D, part 3: substitution commutes with the term relations

`SbR1`–`SbR3` (`Lr*`) and `LamSbH` (`Lls`): invert `Sb(y, u, y')` (`inv_sb`), then
identify the results with the given ones by functionality (`sb_fun`).
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000

/-- `sb_fun` at the premise code `p` (its flat parts `ks`) against a derivation (its parts `ys`). -/
macro "sbf " p:term:max "[" ks:term,* "]" "[" ys:term,* "]" : tactic => `(tactic| (
  ha_inst sb_fun at [$p]
  simp only [funSbP, HA.Formula.pat]; (try wbb_simp); ha_simp
  ha_mp
  inst_front [$ks,*]
  dis_cc
  inst_front [$ys,*]
  dis_cc))

set_option maxHeartbeats 40000000 in
theorem d_FFacts_Lr4 : [] ⊢ₕ F_FFacts_Lr4 := by
  simp only [F_FFacts_Lr4]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  sbf (var 0) [var 13, var 12, var 11, var 10, var 3, var 2, var 1] [var 26, var 25, var 24, var 23, var 22]
  ha_cc
set_option maxHeartbeats 40000000 in
theorem d_FFacts_Lr7 : [] ⊢ₕ F_FFacts_Lr7 := by
  simp only [F_FFacts_Lr7]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  sbf (var 0) [var 13, var 12, var 11, var 10, var 3, var 2, var 1] [var 26, var 25, var 24, var 23, var 22]
  ha_cc
set_option maxHeartbeats 40000000 in
theorem d_FFacts_Lr8 : [] ⊢ₕ F_FFacts_Lr8 := by
  simp only [F_FFacts_Lr8]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  sbf (var 0) [var 13, var 12, var 11, var 10, var 3, var 2, var 1] [var 26, var 25, var 24, var 23, var 22]
  ha_cc
set_option maxHeartbeats 40000000 in
theorem d_FFacts2_Lr1 : [] ⊢ₕ F_FFacts2_Lr1 := by
  simp only [F_FFacts2_Lr1]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  s_ihk 0 [var 4]
  sbf (var 0) [var 21, var 19, var 18, var 16, var 3, var 2, var 1] [var 41, var 35, var 34, var 33, var 32]
  sbf (var 4) [var 21, var 20, var 18, var 17, var 7, var 6, var 5] [var 40, var 39, var 38, var 37, var 36]
  ha_auto
set_option maxHeartbeats 40000000 in
theorem d_FFacts2_Lr6 : [] ⊢ₕ F_FFacts2_Lr6 := by
  simp only [F_FFacts2_Lr6]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  s_ihk 0 [var 4]
  sbf (var 0) [var 21, var 19, var 18, var 16, var 3, var 2, var 1] [var 41, var 35, var 34, var 33, var 32]
  sbf (var 4) [var 21, var 20, var 18, var 17, var 7, var 6, var 5] [var 40, var 39, var 38, var 37, var 36]
  ha_auto
set_option maxHeartbeats 40000000 in
theorem d_FFacts5_Lr5 : [] ⊢ₕ F_FFacts5_Lr5 := by
  simp only [F_FFacts5_Lr5]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  s_ihk 0 [var 4]
  s_ihk 0 [var 8]
  sbf (var 0) [var 29, var 26, var 25, var 22, var 3, var 2, var 1] [var 54, var 43, var 42, var 41, var 40]
  sbf (var 4) [var 29, var 27, var 25, var 23, var 7, var 6, var 5] [var 52, var 51, var 50, var 49, var 48]
  sbf (var 8) [var 29, var 28, var 25, var 24, var 11, var 10, var 9] [var 53, var 47, var 46, var 45, var 44]
  ha_auto
set_option maxHeartbeats 40000000 in
theorem d_FFacts4_Lls : [] ⊢ₕ F_FFacts4_Lls := by
  simp only [F_FFacts4_Lls]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sb; ha_split
  all_goals first | ha_cc | skip
  s_ihk 0 [var 0]
  sbf (var 0) [succ (var 16), var 14, var 13, var 12, var 3, var 2, var 1] [var 30, var 29, var 28, var 27, var 26]
  ha_auto
end PC
