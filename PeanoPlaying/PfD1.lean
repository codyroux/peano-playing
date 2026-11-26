import PeanoPlaying.PfD0

/-!
# Stage D, part 1: the fixed lemmas proved by inversion and introduction

`d_auto` (after `d_norm`): tag clashes, one inversion (`inv_red`), or one rule
(`intro_red`). The others here need a witness or a pair given by hand.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 100000

/-- Invert the `WB` derivation of the context. -/
macro "inv_wb" : tactic => `(tactic| (
  ha_split
  ha_inv
  ha_split
  unfold_wb
  ha_split
  all_goals first
    | ha_cc
    | (ha_chain
       all_goals ha_search2)))

set_option maxHeartbeats 2000000 in
theorem d_TFacts_Lf : [] ⊢ₕ F_TFacts_Lf := by
  simp only [F_TFacts_Lf]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_TFacts_Ls : [] ⊢ₕ F_TFacts_Ls := by
  simp only [F_TFacts_Ls]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_TFacts_Lc : [] ⊢ₕ F_TFacts_Lc := by
  simp only [F_TFacts_Lc]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Lr3 : [] ⊢ₕ F_FFacts_Lr3 := by
  simp only [F_FFacts_Lr3]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Lc4 : [] ⊢ₕ F_FFacts_Lc4 := by
  simp only [F_FFacts_Lc4]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Li7 : [] ⊢ₕ F_FFacts_Li7 := by
  simp only [F_FFacts_Li7]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Lc7 : [] ⊢ₕ F_FFacts_Lc7 := by
  simp only [F_FFacts_Lc7]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Li8 : [] ⊢ₕ F_FFacts_Li8 := by
  simp only [F_FFacts_Li8]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Lc8 : [] ⊢ₕ F_FFacts_Lc8 := by
  simp only [F_FFacts_Lc8]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lh1 : [] ⊢ₕ F_FFacts2_Lh1 := by
  simp only [F_FFacts2_Lh1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lh6 : [] ⊢ₕ F_FFacts2_Lh6 := by
  simp only [F_FFacts2_Lh6]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lpf : [] ⊢ₕ F_FFacts2_Lpf := by
  simp only [F_FFacts2_Lpf]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lps : [] ⊢ₕ F_FFacts2_Lps := by
  simp only [F_FFacts2_Lps]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lca1 : [] ⊢ₕ F_FFacts2_Lca1 := by
  simp only [F_FFacts2_Lca1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lcb1 : [] ⊢ₕ F_FFacts2_Lcb1 := by
  simp only [F_FFacts2_Lcb1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lca6 : [] ⊢ₕ F_FFacts2_Lca6 := by
  simp only [F_FFacts2_Lca6]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lcb6 : [] ⊢ₕ F_FFacts2_Lcb6 := by
  simp only [F_FFacts2_Lcb6]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts4_Lh2 : [] ⊢ₕ F_FFacts4_Lh2 := by
  simp only [F_FFacts4_Lh2]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts4_Lbt : [] ⊢ₕ F_FFacts4_Lbt := by
  simp only [F_FFacts4_Lbt]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lnz : [] ⊢ₕ F_FFacts5_Lnz := by
  simp only [F_FFacts5_Lnz]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lrz : [] ⊢ₕ F_FFacts5_Lrz := by
  simp only [F_FFacts5_Lrz]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lns : [] ⊢ₕ F_FFacts5_Lns := by
  simp only [F_FFacts5_Lns]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lrs : [] ⊢ₕ F_FFacts5_Lrs := by
  simp only [F_FFacts5_Lrs]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lrc : [] ⊢ₕ F_FFacts5_Lrc := by
  simp only [F_FFacts5_Lrc]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_L1 : [] ⊢ₕ F_FFacts5_L1 := by
  simp only [F_FFacts5_L1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_L3 : [] ⊢ₕ F_FFacts5_L3 := by
  simp only [F_FFacts5_L3]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lh5 : [] ⊢ₕ F_FFacts5_Lh5 := by
  simp only [F_FFacts5_Lh5]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lca : [] ⊢ₕ F_FFacts5_Lca := by
  simp only [F_FFacts5_Lca]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lcb : [] ⊢ₕ F_FFacts5_Lcb := by
  simp only [F_FFacts5_Lcb]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Lcc : [] ⊢ₕ F_FFacts5_Lcc := by
  simp only [F_FFacts5_Lcc]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lz : [] ⊢ₕ F_FFacts6_Lz := by
  simp only [F_FFacts6_Lz]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Ll : [] ⊢ₕ F_FFacts6_Ll := by
  simp only [F_FFacts6_Ll]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lr : [] ⊢ₕ F_FFacts6_Lr := by
  simp only [F_FFacts6_Lr]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lcl : [] ⊢ₕ F_FFacts6_Lcl := by
  simp only [F_FFacts6_Lcl]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lb1 : [] ⊢ₕ F_FFacts6_Lb1 := by
  simp only [F_FFacts6_Lb1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lb6 : [] ⊢ₕ F_FFacts6_Lb6 := by
  simp only [F_FFacts6_Lb6]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lu4 : [] ⊢ₕ F_FFacts6_Lu4 := by
  simp only [F_FFacts6_Lu4]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lu7 : [] ⊢ₕ F_FFacts6_Lu7 := by
  simp only [F_FFacts6_Lu7]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts6_Lu8 : [] ⊢ₕ F_FFacts6_Lu8 := by
  simp only [F_FFacts6_Lu8]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_TFacts_Lcf : [] ⊢ₕ F_TFacts_Lcf := by
  simp only [F_TFacts_Lcf]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_TFacts_Lcs : [] ⊢ₕ F_TFacts_Lcs := by
  simp only [F_TFacts_Lcs]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
/-- `∀∀∃ App`: pairs exist. -/
theorem d_TFacts_La : [] ⊢ₕ F_TFacts_La := by
  simp only [F_TFacts_La]; d_norm
  apply Proves.allI; apply Proves.allI; ha_simp
  t_pair (var 1) (var 0)
  t_pair (tg! 1) (var 0)
  ha_auto

set_option maxHeartbeats 2000000 in
/-- `∀f z y. ∃r. r = rect z f y`. -/
theorem d_FFacts5_Lrt : [] ⊢ₕ F_FFacts5_Lrt := by
  simp only [F_FFacts5_Lrt]; d_norm
  apply Proves.allI; apply Proves.allI; apply Proves.allI; ha_simp
  t_pair (var 2) (var 0)
  t_pair (var 2) (var 0)
  t_pair (tg! 5) (var 0)
  ha_auto

set_option maxHeartbeats 2000000 in
/-- `Red_nat` is closed under weak-head expansion. -/
theorem d_TFacts_Ln : [] ⊢ₕ F_TFacts_Ln := by
  simp only [F_TFacts_Ln]; d_norm; ha_intros; ha_split
  refine Proves.exI (t := var 5) ?_; ha_simp
  refine Proves.exI (t := var 4) ?_; ha_simp
  apply Proves.andI
  · ha_split; intro_red
  · ha_auto

set_option maxHeartbeats 2000000 in
/-- Numerals are reducible. -/
theorem d_FFacts5_Lnr : [] ⊢ₕ F_FFacts5_Lnr := by
  simp only [F_FFacts5_Lnr]; d_norm; ha_intros; ha_split
  refine Proves.exI (t := var 3) ?_; ha_simp
  refine Proves.exI (t := var 2) ?_; ha_simp
  apply Proves.andI
  · intro_red
  · ha_auto

set_option maxHeartbeats 2000000 in
/-- `0 ∈ Red_nat`. -/
theorem d_FFacts_Lb3 : [] ⊢ₕ F_FFacts_Lb3 := by
  simp only [F_FFacts_Lb3]; d_norm; ha_intros; ha_split
  refine Proves.exI (t := zero) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  apply Proves.andI
  · intro_red
  · intro_red

set_option maxHeartbeats 2000000 in
/-- `WB(0, r, r') ⊃ r = r'`. -/
theorem d_FFacts5_L0 : [] ⊢ₕ F_FFacts5_L0 := by
  simp only [F_FFacts5_L0]; d_norm; ha_intros; inv_wb

set_option maxHeartbeats 2000000 in
/-- `WB(S i, r, r') ⊃ ∃r1. r ⟶wh r1 ∧ WB(i, r1, r')`. -/
theorem d_FFacts5_Lsw : [] ⊢ₕ F_FFacts5_Lsw := by
  simp only [F_FFacts5_Lsw]; d_norm; ha_intros; inv_wb

/-! ## The inversion lemmas `Sb(y, u, y') ⊃ ∃x'. Sb(x, u, x')` (replacing the false `Lsb`, `Lt`) -/

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Le4 : [] ⊢ₕ F_FFacts_Le4 := by
  simp only [F_FFacts_Le4]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Le7 : [] ⊢ₕ F_FFacts_Le7 := by
  simp only [F_FFacts_Le7]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts_Le8 : [] ⊢ₕ F_FFacts_Le8 := by
  simp only [F_FFacts_Le8]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lea1 : [] ⊢ₕ F_FFacts2_Lea1 := by
  simp only [F_FFacts2_Lea1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Leb1 : [] ⊢ₕ F_FFacts2_Leb1 := by
  simp only [F_FFacts2_Leb1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Lea6 : [] ⊢ₕ F_FFacts2_Lea6 := by
  simp only [F_FFacts2_Lea6]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts2_Leb6 : [] ⊢ₕ F_FFacts2_Leb6 := by
  simp only [F_FFacts2_Leb6]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts4_Ll1 : [] ⊢ₕ F_FFacts4_Ll1 := by
  simp only [F_FFacts4_Ll1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Ler1 : [] ⊢ₕ F_FFacts5_Ler1 := by
  simp only [F_FFacts5_Ler1]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Ler2 : [] ⊢ₕ F_FFacts5_Ler2 := by
  simp only [F_FFacts5_Ler2]; d_norm; d_auto

set_option maxHeartbeats 2000000 in
theorem d_FFacts5_Ler3 : [] ⊢ₕ F_FFacts5_Ler3 := by
  simp only [F_FFacts5_Ler3]; d_norm; d_auto

end PC
