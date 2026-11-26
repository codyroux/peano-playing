import PeanoPlaying.PfSbQ

/-!
# Stage D: substitution facts have results

`LamE0H` (`Ll0`), `PhiE1H` (`Lp1`), `PhiE2H` (`Lp2`): substitution of a closed term
into the body of a closed λ, or into the input or output of a substitution fact, has
a result. From `sbEx`, `sbSbIn` and `sbSbOut`.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000

set_option maxHeartbeats 400000000 in
theorem d_FFacts4_Ll0 : [] ⊢ₕ F_FFacts4_Ll0 := by
  simp only [F_FFacts4_Ll0]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sh; ha_split
  all_goals first | ha_cc | skip
  -- the λ rule: the body is the input of a shift premise
  s_ihk 0 [var 0]
  dis_cc
  ha_inst sbEx at [var 0]
  simp only [sbExP, SbD, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [succ (var 16), var 15, var 32, var 12, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, var 30, var 29, var 28, var 27, var 26]
  dis_cc
  ha_hyp

set_option maxHeartbeats 400000000 in
theorem d_FFacts4_Lp1 : [] ⊢ₕ F_FFacts4_Lp1 := by
  simp only [F_FFacts4_Lp1]; d_norm; ha_intros; ha_split
  ha_inst sbSbIn at [var 0]
  simp only [sbSbInP, SbD, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [succ zero, var 11, var 10, var 9, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, var 8, var 7, var 6, var 5, var 4]
  dis_cc
  ha_hyp

set_option maxHeartbeats 400000000 in
theorem d_FFacts4_Lp2 : [] ⊢ₕ F_FFacts4_Lp2 := by
  simp only [F_FFacts4_Lp2]; d_norm; ha_intros; ha_split
  ha_inst sbSbOut at [var 0]
  simp only [sbSbOutP, SbD, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 11, var 10, var 9, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, var 8, var 7, var 6, var 5, var 4]
  dis_cc
  ha_hyp

end PC
