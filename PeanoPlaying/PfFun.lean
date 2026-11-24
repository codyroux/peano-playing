import PeanoPlaying.PfTot

/-!
# Opening is a function, inside HA

* `ot_fun`, `of_fun`: two openings of the same code at the same index by
  the same term agree.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

/-- Add a closed HA lemma (not in the DSL) to the context. -/
macro "g_have' " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  try ha_simp))

/-- Refute `x < x`, `x < y < x`. -/
macro "lt_clash" : tactic => `(tactic| (
  g_have' lt_irrefl
  g_have' lt_trans
  ha_chain))

set_option maxHeartbeats 0 in
theorem ot_fun : [] ⊢ₕ (fAll fun u => fAll fun d => fAll fun t => fAll fun o => fAll fun o' =>
    fImp (OtH (pv d) (pv t) (pv u) (pv o)) (fImp (OtH (pv d) (pv t) (pv u) (pv o'))
      (fEq o o'))) 0 := by
  g_simp
  apply Proves.allI; ha_simp
  g_ind
  g_apply inv_ot
  g_apply inv_ot
  ha_split
  all_goals first
    | ha_cc
    | (lt_clash; done)
    | (g_have lt_ofNil_inner
       g_have lt_ofNil_snd
       ha_chain)

end PC
