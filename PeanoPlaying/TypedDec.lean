import PeanoPlaying.HATypedDec

/-!
# `HA ⊢ ∀c. Typed(c) ∨ ¬Typed(c)`
-/

namespace Rz
open DSL HA
open HA.Tm (var zero succ add mul)

theorem ruleσ_eq : Rz.ruleσ = HA.ruleσ := by
  funext s t i x k
  rcases k with _ | _ | _ | _ | k <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The typing judgment of `Encode.lean` is the derivability of `tyF 0 c 0`
with the definitions of `HATable.lean`. -/
theorem Typed_eq : Typed = (TyH (pn 0) (pv (lv 0)) (pn 0)) 2 := by
  simp [Typed, TypedD, fDer, fRule, ruleσ_eq, TyH, fDerH, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

set_option maxHeartbeats 0 in
/-- **Decidability of typing**: `HA ⊢ ∀c ∀m. Typed(c) ∨ ¬Typed(c)` (with
`c, m` the variables `1, 0` of `Typed`, as in `NormStmt`). -/
theorem typed_dec : [] ⊢ₕ ∀' (∀' (Typed ⋎ ¬' Typed)) := by
  rw [Typed_eq]
  dsl_simp'
  apply Proves.allI; apply Proves.allI; hs
  -- `m, c` are `0, 1`
  ha_inst ty_dec at [var 1, zero]
  dsl_simp'; hs; ha_split
  · -- `A` is `3`
    eqdec (var 3), zero
    · apply Proves.orI₁; ha_auto
    · apply Proves.orI₂; ha_intros; ha_split
      ha_chain
  · apply Proves.orI₂; ha_intros; ha_split
    ha_chain

end Rz
