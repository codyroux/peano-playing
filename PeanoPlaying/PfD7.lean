import PeanoPlaying.PfD6

/-!
# Stage D: substitution into closed terms (`Lw`, `Lcl`)

`Lw` (`LcwH`): substitution into a closed term changes nothing (`sbId` and functionality).
`clSb`: substituting a closed `u` at index `k` into a term whose variables are below `k + 1`
gives a term whose variables are below `k`; by induction over the shift fact, inverting
the substitution fact. `Lcl` (`ClLamH`): the body of a closed λ with a closed term
substituted is closed.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000

set_option maxHeartbeats 400000000 in
theorem d_FFacts3_Lw : [] ⊢ₕ F_FFacts3_Lw := by
  simp only [F_FFacts3_Lw]; d_norm; ha_intros; ha_split
  refine Proves.cut (φ := zero ≐ add zero zero) (by ha_ring) ?_
  ha_inst sbId at [var 0]
  simp only [sbIdP, SbD, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 10, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, zero, var 9]
  dis_cc
  ha_split
  ha_inst sb_fun at [var 8]
  simp only [funSbP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [zero, var 14, var 13, var 12, var 11, var 10, var 9]
  dis_cc
  inst_front [var 14, var 3, var 2, var 1, var 0]
  dis_cc
  ha_cc

set_option maxHeartbeats 4000000 in
theorem sh_eq : [] ⊢ₕ (∀ₕ c d a b, fEq a b →ₕ ShD (pv c) (pv d) (pv a) (pv a) →ₕ ShD (pv c) (pv d) (pv b) (pv b)) 0 := by
  simp only [ShD]; wb_simp; ha_intros; ha_split
  refine Proves.exI (t := var 3) ?_; try ha_simp
  apply Proves.andI; · ha_cc
  refine Proves.exI (t := var 2) ?_; try ha_simp
  apply Proves.andI; · ha_cc
  refine Proves.exI (t := var 1) ?_; try ha_simp
  apply Proves.andI; · ha_cc
  refine Proves.exI (t := var 0) ?_; try ha_simp
  apply Proves.andI; · ha_cc
  ha_hyp

def clP : HA.Formula :=
  (∀ₕ c t p3 p2 p1, fPF t t p3 →ₕ fPF (tN 1) p3 p2 →ₕ fPF c p2 p1 →ₕ fPF (tN 0) p1 (lv 0) →ₕ
    ∀ₕ k u r, c =ₕ tS k →ₕ
    ∀ₕ q3 q2 q1 z, fPF u u q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ fPF (tN 0) q1 z →ₕ fDerRd z →ₕ
    ∀ₕ s3 s2 s1 y, fPF u r s3 →ₕ fPF t s3 s2 →ₕ fPF k s2 s1 →ₕ fPF (tN 1) s1 y →ₕ fDerRd y →ₕ
    ShD (pv k) (pn 1) (pv r) (pv r)) 1

set_option maxHeartbeats 400000000 in
theorem cl_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ clP.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    clP.pat (.var 0))))) := by
  simp only [clP, ShD, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
  all_goals (inv_der; inv_front inv_sb; ha_split)
  all_goals first | ha_cc | skip
  · -- var below / sb below
    c_use sh_var_lt at [var 33, succ zero, var 7, var 0, var 31]
    ha_hyp
  · -- var below / sb itself
    refine Proves.cut (φ := zero ≐ add zero zero) (by ha_ring) ?_
    refine Proves.cut (φ := var 35 ≐ add zero (var 35)) (by ha_ring) ?_
    ha_inst shId at [var 29]
    simp only [shIdP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
    repeat ha_mp
    inst_front [zero, var 34, var 32, var 31, var 30]
    dis_cc
    inst_front [zero, zero, var 11]
    dis_cc
    ha_split
    s_ihk 0 [var 4]
    dis_cc
    ha_inst sh_fun at [var 4]
    simp only [funShP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
    repeat ha_mp
    inst_front [zero, var 15, var 14, var 13, var 7, var 6, var 5]
    dis_cc
    inst_front [var 38, var 3, var 2, var 1, var 0]
    dis_cc
    ha_inst shId at [var 33]
    simp only [shIdP, HA.Formula.pat]; (try wb_simp); (try ha_simp)
    repeat ha_mp
    inst_front [zero, var 38, var 36, var 35, var 34]
    dis_cc
    inst_front [var 39, var 39, succ zero]
    dis_cc
    cs_use sh_eq at [var 39, succ zero, var 38, var 37]
    ha_hyp
  · -- var below / sb above: impossible
    refine Proves.cut (φ := var 21 ≐ succ (var 8)) (by ha_cc) ?_
    refine Proves.cut (φ := var 19 ≐ succ (add (var 8) (var 6))) (by ha_cc) ?_
    refine Proves.cut (φ := succ (var 8) ≐ add (succ (var 8)) (succ (add (var 6) (var 12)))) (by ha_ring) ?_
    exact Proves.lt_ne (lt_add_succ _ _) (Proves.hyp List.mem_cons_self)
  · -- var above: impossible
    refine Proves.cut (φ := add (add (var 21) (var 19)) (var 20) ≐ add (var 21) (var 19)) (by ha_cc) ?_
    refine Proves.cut (φ := var 20 ≐ succ zero) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 21) (var 19) ≐ succ (add (var 21) (var 19))) (by ha_ring) ?_
    exact Proves.lt_ne (Proves.lt_self_succ _) (Proves.hyp List.mem_cons_self)
  · -- var above: impossible
    refine Proves.cut (φ := add (add (var 23) (var 21)) (var 22) ≐ add (var 23) (var 21)) (by ha_cc) ?_
    refine Proves.cut (φ := var 22 ≐ succ zero) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 23) (var 21) ≐ succ (add (var 23) (var 21))) (by ha_ring) ?_
    exact Proves.lt_ne (Proves.lt_self_succ _) (Proves.hyp List.mem_cons_self)
  · -- var above: impossible
    refine Proves.cut (φ := add (add (var 20) (var 18)) (var 19) ≐ add (var 20) (var 18)) (by ha_cc) ?_
    refine Proves.cut (φ := var 19 ≐ succ zero) (by ha_cc) ?_
    refine Proves.cut (φ := add (var 20) (var 18) ≐ succ (add (var 20) (var 18))) (by ha_ring) ?_
    exact Proves.lt_ne (Proves.lt_self_succ _) (Proves.hyp List.mem_cons_self)
  · -- lam
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 2 [var 20]
    inst_front [succ (var 36), var 33, var 23, var 22, var 21]
    dis_cc
    inst_front [succ (var 47), var 46, var 12]
    dis_cc
    inst_front [var 44, var 43, var 42, var 41]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    ha_split
    intro_red
  · -- zero
    intro_red
  · -- unary (4)
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 2 [var 18]
    inst_front [var 31, var 29, var 21, var 20, var 19]
    dis_cc
    inst_front [var 43, var 42, var 10]
    dis_cc
    inst_front [var 40, var 39, var 38, var 37]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    ha_split
    intro_red
  · -- unary (7)
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 2 [var 18]
    inst_front [var 31, var 29, var 21, var 20, var 19]
    dis_cc
    inst_front [var 43, var 42, var 10]
    dis_cc
    inst_front [var 40, var 39, var 38, var 37]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    ha_split
    intro_red
  · -- unary (8)
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 2 [var 18]
    inst_front [var 31, var 29, var 21, var 20, var 19]
    dis_cc
    inst_front [var 43, var 42, var 10]
    dis_cc
    inst_front [var 40, var 39, var 38, var 37]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    ha_split
    intro_red
  · -- binary (1)
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 0 [var 4]
    dis_cc
    s_ihk 2 [var 26]
    inst_front [var 47, var 44, var 29, var 28, var 27]
    dis_cc
    inst_front [var 59, var 58, var 16]
    dis_cc
    inst_front [var 56, var 55, var 54, var 53]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 30]
    inst_front [var 47, var 45, var 33, var 32, var 31]
    dis_cc
    inst_front [var 59, var 58, var 17]
    dis_cc
    inst_front [var 56, var 55, var 54, var 53]
    dis_cc
    inst_front [var 7, var 6, var 5, var 4]
    dis_cc
    ha_split
    intro_red
  · -- binary (6)
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 0 [var 4]
    dis_cc
    s_ihk 2 [var 26]
    inst_front [var 47, var 44, var 29, var 28, var 27]
    dis_cc
    inst_front [var 59, var 58, var 16]
    dis_cc
    inst_front [var 56, var 55, var 54, var 53]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 30]
    inst_front [var 47, var 45, var 33, var 32, var 31]
    dis_cc
    inst_front [var 59, var 58, var 17]
    dis_cc
    inst_front [var 56, var 55, var 54, var 53]
    dis_cc
    inst_front [var 7, var 6, var 5, var 4]
    dis_cc
    ha_split
    intro_red
  · -- rect
    s_ihk 0 [var 0]
    dis_cc
    s_ihk 0 [var 4]
    dis_cc
    s_ihk 0 [var 8]
    dis_cc
    s_ihk 2 [var 33]
    inst_front [var 62, var 58, var 36, var 35, var 34]
    dis_cc
    inst_front [var 73, var 72, var 22]
    dis_cc
    inst_front [var 70, var 69, var 68, var 67]
    dis_cc
    inst_front [var 3, var 2, var 1, var 0]
    dis_cc
    s_ihk 2 [var 37]
    inst_front [var 62, var 59, var 40, var 39, var 38]
    dis_cc
    inst_front [var 73, var 72, var 23]
    dis_cc
    inst_front [var 70, var 69, var 68, var 67]
    dis_cc
    inst_front [var 7, var 6, var 5, var 4]
    dis_cc
    s_ihk 2 [var 41]
    inst_front [var 62, var 60, var 44, var 43, var 42]
    dis_cc
    inst_front [var 73, var 72, var 24]
    dis_cc
    inst_front [var 70, var 69, var 68, var 67]
    dis_cc
    inst_front [var 11, var 10, var 9, var 8]
    dis_cc
    ha_split
    intro_red
/-- **Substituting a closed term at `k` into a term with variables below `k + 1` gives a
term with variables below `k`.** -/
theorem clSb : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ clP.pat (.var 0)) :=
  HA.der_ind JustRed clP cl_step

set_option maxHeartbeats 400000000 in
theorem d_FFacts4_Lcl : [] ⊢ₕ F_FFacts4_Lcl := by
  simp only [F_FFacts4_Lcl]; d_norm; ha_intros; ha_split
  inv_der; inv_front inv_sh; ha_split
  all_goals first | ha_cc | skip
  -- the λ rule: the body `a` has its variables below `1`
  s_ihk 0 [var 0]
  dis_cc
  ha_inst clSb at [var 0]
  simp only [clP, ShD, HA.Formula.pat]; (try wb_simp); (try ha_simp)
  repeat ha_mp
  inst_front [succ (var 16), var 37, var 3, var 2, var 1]
  dis_cc
  inst_front [zero, var 35, var 34]
  dis_cc
  inst_front [var 29, var 28, var 27, var 26]
  dis_cc
  inst_front [var 33, var 32, var 31, var 30]
  dis_cc
  ha_hyp

end PC
