import PeanoPlaying.PfWB

/-!
# The auxiliary fixed object formulas (bundle stage B)

Besides the seven codes packed in `K` (`PfTait.lean`: `objNormEx`, `objApp`,
`objFst`, `objSnd`, `objClosed`, `objSb`, `objWh`), the bundle `FFacts*`
quantifies over more fixed codes of object formulas. The bundle is true with
the witness `(codeOf d φ).code` for the formulas below.

**Convention.** A code with `d` dangling indices is `encF ρ d φ`: the free
variable `var k` (`k < d`) of `φ` is the dangling index `bv k`. The argument
orders below are those fixed by the renaming lists of the Horn lemmas that use
the codes (`scripts/genrect*.py`, `genfund4.py`, `genfund7.py`, `gensh.py`):
the lemma `∀x₁ … xₙ. …` uses the occurrence `R[ℓ]`, with `bv k ↦ ℓ[k]`.

*Free codes* (only the fixed lemmas constrain them):

| code  | `d` | meaning (`x₀` = `bv 0`, …)                       |
|-------|-----|--------------------------------------------------|
| `num` | 2   | `Num(x₀, x₁)`: `x₀` is the numeral of `x₁`       |
| `zr`  | 1   | `x₀ = ⟨3, 0⟩` (the term `zero`)                   |
| `sc`  | 2   | `x₀ = ⟨4, x₁⟩` (`succ x₁`)                        |
| `rc`  | 4   | `x₀ = rect x₂ x₃ x₁ = ⟨5, ⟨x₂, ⟨x₃, x₁⟩⟩⟩`         |
| `wb`  | 3   | `WB(x₂, x₀, x₁)`: `x₀` reaches `x₁` in `x₂` steps |
| `Rp`  | 3   | `x₀ = ⟨6, ⟨x₂, x₁⟩⟩` (`pair x₂ x₁`)               |
| `Lm`  | 3   | `x₀ = ⟨2, ⟨x₂, x₁⟩⟩` (`λ_{x₂} x₁`)                |
| `sb1` | 3   | `Sb₁`: `x₀` is `x₂` with index `1` replaced by `x₁` |
| `sh`  | 2   | `Sh(x₁, x₀)`: shifting `x₀` at cutoff `x₁` is the identity |
| `PN1` | 2   | `Norm(x₀, x₁)`                                    |
| `PN2` | 3   | `∃y. WB(x₂, x₀, y) ∧ Num(y, x₁)`                  |

*Shape-fixed atoms* (the bundle gives their codes exactly):
`PairAtF P tk` is `pair(k̄, x₁, x₀)`, `PairAt0F P tk ta` is `pair(k̄, ā, x₀)`,
`PairAt3F Q` is `pair(x₂, x₁, x₀)`, `EqAtF E` is `x₀ = x₁`, `SuccAtF S` is
`x₀ = S x₁`, `ZeroAtF Z` is `x₀ = 0`.

Each formula comes with `*_bnd` (no free variable beyond its dangling
indices, so the code does not depend on the parameter assignment, `encF_bnd`)
and `sat_*` (its meaning).
-/

namespace PC
open HA Rz Rz.DSL D PT

/-! ## Free variables below `d` -/

def tmBnd (d : Nat) : HA.Tm → Bool
  | .var k => decide (k < d)
  | .zero => true
  | .succ t => tmBnd d t
  | .add t u => tmBnd d t && tmBnd d u
  | .mul t u => tmBnd d t && tmBnd d u

/-- Every free variable of `φ` (under `d` outer binders) is below `d`. -/
def fmBnd : Nat → HA.Formula → Bool
  | d, .eq t u => tmBnd d t && tmBnd d u
  | _, .bot => true
  | d, .and φ ψ => fmBnd d φ && fmBnd d ψ
  | d, .or φ ψ => fmBnd d φ && fmBnd d ψ
  | d, .imp φ ψ => fmBnd d φ && fmBnd d ψ
  | d, .ex φ => fmBnd (d + 1) φ
  | d, .all φ => fmBnd (d + 1) φ

theorem encT_bnd (ρ ρ' : Nat → Nat) (d : Nat) : ∀ t : HA.Tm, tmBnd d t = true → encT ρ d t = encT ρ' d t
  | .var k, h => by simp only [tmBnd, decide_eq_true_eq] at h; simp [encT, h]
  | .zero, _ => rfl
  | .succ t, h => by simp only [tmBnd] at h; simp [encT, encT_bnd ρ ρ' d t h]
  | .add t u, h => by
    simp only [tmBnd, Bool.and_eq_true] at h; simp [encT, encT_bnd ρ ρ' d t h.1, encT_bnd ρ ρ' d u h.2]
  | .mul t u, h => by
    simp only [tmBnd, Bool.and_eq_true] at h; simp [encT, encT_bnd ρ ρ' d t h.1, encT_bnd ρ ρ' d u h.2]

/-- A formula with no free variable beyond its `d` dangling indices has one code. -/
theorem encF_bnd (ρ ρ' : Nat → Nat) : ∀ (φ : HA.Formula) (d : Nat), fmBnd d φ = true → encF ρ d φ = encF ρ' d φ
  | .eq t u, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encT_bnd ρ ρ' d t h.1, encT_bnd ρ ρ' d u h.2]
  | .bot, _, _ => rfl
  | .and φ ψ, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encF_bnd ρ ρ' φ d h.1, encF_bnd ρ ρ' ψ d h.2]
  | .or φ ψ, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encF_bnd ρ ρ' φ d h.1, encF_bnd ρ ρ' ψ d h.2]
  | .imp φ ψ, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encF_bnd ρ ρ' φ d h.1, encF_bnd ρ ρ' ψ d h.2]
  | .ex φ, d, h => by simp only [fmBnd] at h; simp [encF, encF_bnd ρ ρ' φ (d + 1) h]
  | .all φ, d, h => by simp only [fmBnd] at h; simp [encF, encF_bnd ρ ρ' φ (d + 1) h]

/-! ## The free codes -/

/-- `Num(x₀, x₁)`: `Der_Red(num(x₀, x₁))`. -/
def objNum : HA.Formula := (buildF (numP (pv (lv 1)) (pv (lv 0))) fDerRd) 2
/-- `x₀ = ⟨3, 0⟩`. -/
def objZr : HA.Formula := (fIsF (lv 0) (pp (pn 3) (pn 0))) 1
/-- `x₀ = ⟨4, x₁⟩`. -/
def objSc : HA.Formula := (fIsF (lv 1) (pp (pn 4) (pv (lv 0)))) 2
/-- `x₀ = rect x₂ x₃ x₁`. -/
def objRect : HA.Formula := (fIsF (lv 3) (rectP (pv (lv 1)) (pv (lv 0)) (pv (lv 2)))) 4
/-- `WB(x₂, x₀, x₁)`: `Der_WB(⟨x₂, ⟨x₀, x₁⟩⟩)`. -/
def objWB : HA.Formula := (WBH (pv (lv 0)) (pv (lv 2)) (pv (lv 1))) 3
/-- `x₀ = ⟨6, ⟨x₂, x₁⟩⟩`. -/
def objPair : HA.Formula := (fIsF (lv 2) (pp (pn 6) (pp (pv (lv 0)) (pv (lv 1))))) 3
/-- `x₀ = ⟨2, ⟨x₂, x₁⟩⟩`. -/
def objLam : HA.Formula := (fIsF (lv 2) (pp (pn 2) (pp (pv (lv 0)) (pv (lv 1))))) 3
/-- `Sb₁`: `Der_Red(sb(1, x₂, x₁, x₀))`. -/
def objSb1 : HA.Formula := (buildF (sbP (pn 1) (pv (lv 0)) (pv (lv 1)) (pv (lv 2))) fDerRd) 3
/-- `Sh(x₁, x₀)`: `Der_Red(sh(x₁, 1, x₀, x₀))`. -/
def objSh : HA.Formula := (buildF (shP (pv (lv 0)) (pn 1) (pv (lv 1)) (pv (lv 1))) fDerRd) 2
/-- `Norm(x₀, x₁)`: `∃y. wn(x₀, y) ∧ num(y, x₁)`. -/
def objPN1 : HA.Formula :=
  (fEx fun y => fAnd (WnH (pv (lv 1)) (pv y)) (buildF (numP (pv y) (pv (lv 0))) fDerRd)) 2
/-- `∃y. WB(x₂, x₀, y) ∧ Num(y, x₁)`. -/
def objPN2 : HA.Formula :=
  (fEx fun y => fAnd (WBH (pv (lv 0)) (pv (lv 2)) (pv y)) (buildF (numP (pv y) (pv (lv 1))) fDerRd)) 3

/-! ## The shape-fixed atoms -/

/-- `pair(k̄, x₁, x₀)` (`PairAtF`). -/
def objPairAt (k : Nat) : HA.Formula := HA.Formula.pair (HA.Tm.num k) (.var 1) (.var 0)
/-- `pair(k̄, ā, x₀)` (`PairAt0F`). -/
def objPairAt0 (k a : Nat) : HA.Formula := HA.Formula.pair (HA.Tm.num k) (HA.Tm.num a) (.var 0)
/-- `pair(x₂, x₁, x₀)` (`PairAt3F`). -/
def objPairAt3 : HA.Formula := HA.Formula.pair (.var 2) (.var 1) (.var 0)
/-- `x₀ = x₁` (`EqAtF`). -/
def objEqAt : HA.Formula := .eq (.var 0) (.var 1)
/-- `x₀ = S x₁` (`SuccAtF`). -/
def objSuccAt : HA.Formula := .eq (.var 0) (.succ (.var 1))
/-- `x₀ = 0` (`ZeroAtF`). -/
def objZeroAt : HA.Formula := .eq (.var 0) .zero

/-! ## No stray free variables -/

section Bnd
set_option maxRecDepth 100000

theorem tmBnd_num (d k : Nat) : tmBnd d (HA.Tm.num k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [HA.Tm.num, tmBnd] using ih

theorem objNum_bnd : fmBnd 2 objNum = true := by decide
theorem objZr_bnd : fmBnd 1 objZr = true := by decide
theorem objSc_bnd : fmBnd 2 objSc = true := by decide
theorem objRect_bnd : fmBnd 4 objRect = true := by decide
theorem objWB_bnd : fmBnd 3 objWB = true := by decide
theorem objPair_bnd : fmBnd 3 objPair = true := by decide
theorem objLam_bnd : fmBnd 3 objLam = true := by decide
theorem objSb1_bnd : fmBnd 3 objSb1 = true := by decide
theorem objSh_bnd : fmBnd 2 objSh = true := by decide
theorem objPN1_bnd : fmBnd 2 objPN1 = true := by decide
theorem objPN2_bnd : fmBnd 3 objPN2 = true := by decide
theorem objPairAt_bnd (k : Nat) : fmBnd 2 (objPairAt k) = true := by
  simp [objPairAt, HA.Formula.pair, fmBnd, tmBnd, tmBnd_num]
theorem objPairAt0_bnd (k a : Nat) : fmBnd 1 (objPairAt0 k a) = true := by
  simp [objPairAt0, HA.Formula.pair, fmBnd, tmBnd, tmBnd_num]
theorem objPairAt3_bnd : fmBnd 3 objPairAt3 = true := by decide
theorem objEqAt_bnd : fmBnd 2 objEqAt = true := by decide
theorem objSuccAt_bnd : fmBnd 2 objSuccAt = true := by decide
theorem objZeroAt_bnd : fmBnd 1 objZeroAt = true := by decide

end Bnd

/-! ## Meaning -/

local notation "npair" => _root_.npair

@[simp] theorem sat_pairF (e : Nat → Nat) (a b z : HA.Tm) :
    sat e (HA.Formula.pair a b z) ↔ eval e z = npair (eval e a) (eval e b) := by
  simp only [HA.Formula.pair, sat_eq, eval]; exact pair_iff _ _ _

@[simp] theorem sat_fPF (e : Nat → Nat) (d : Nat) (a b z : T) :
    sat e (fPF a b z d) ↔ eval e (z d) = npair (eval e (a d)) (eval e (b d)) := by
  simp only [fPF, HA.Formula.pair, sat_eq, eval]; exact pair_iff _ _ _

/-- The rules of `JustWB`, semantically. -/
def RWB (E : Nat → Prop) (x : Nat) : Prop :=
  (∃ r, x = npair 0 (npair r r)) ∨
  (∃ k r r1 r', x = npair (k + 1) (npair r r') ∧ DerSem RRed (whF r r1) ∧ E (npair k (npair r1 r')))

set_option maxHeartbeats 4000000 in
theorem sat_JustWB (e : Nat → Nat) : sat e JustWB ↔ RWB (Below (e 3) (e 2) (e 1)) (e 0) := by
  simp [JustWB, wbRules, fOrs, fAnds, RWB, Below, sat_der _ _ sat_JustRed, sat_fe, whF]

/-- `Der_Red` and `Der_WB` atoms. -/
theorem sat_derRed (e : Nat → Nat) (f : HA.Tm) :
    sat e (HA.Formula.der JustRed f) ↔ DerSem RRed (eval e f) := sat_der _ _ sat_JustRed e f
theorem sat_derWB (e : Nat → Nat) (f : HA.Tm) :
    sat e (HA.Formula.der JustWB f) ↔ DerSem RWB (eval e f) := sat_der _ _ sat_JustWB e f

section Sat
set_option maxHeartbeats 4000000

theorem sat_objNum (e : Nat → Nat) : sat e objNum ↔ DerSem RRed (numF (e 0) (e 1)) := by
  simp [objNum, sat_derRed, numF]
theorem sat_objZr (e : Nat → Nat) : sat e objZr ↔ e 0 = npair 3 0 := by
  simp [objZr]
theorem sat_objSc (e : Nat → Nat) : sat e objSc ↔ e 0 = npair 4 (e 1) := by
  simp [objSc]
theorem sat_objRect (e : Nat → Nat) : sat e objRect ↔ e 0 = rectC (e 2) (e 3) (e 1) := by
  simp [objRect, rectC]
theorem sat_objWB (e : Nat → Nat) : sat e objWB ↔ DerSem RWB (npair (e 2) (npair (e 0) (e 1))) := by
  simp [objWB, sat_derWB]
theorem sat_objPair (e : Nat → Nat) : sat e objPair ↔ e 0 = npair 6 (npair (e 2) (e 1)) := by
  simp [objPair]
theorem sat_objLam (e : Nat → Nat) : sat e objLam ↔ e 0 = npair 2 (npair (e 2) (e 1)) := by
  simp [objLam]
theorem sat_objSb1 (e : Nat → Nat) : sat e objSb1 ↔ DerSem RRed (sbF 1 (e 2) (e 1) (e 0)) := by
  simp [objSb1, sat_derRed, sbF]
theorem sat_objSh (e : Nat → Nat) : sat e objSh ↔ DerSem RRed (shF (e 1) 1 (e 0) (e 0)) := by
  simp [objSh, sat_derRed, shF]
theorem sat_objPN1 (e : Nat → Nat) :
    sat e objPN1 ↔ ∃ y, DerSem RRed (wnF (e 0) y) ∧ DerSem RRed (numF y (e 1)) := by
  simp [objPN1, sat_derRed, wnF, numF]
theorem sat_objPN2 (e : Nat → Nat) :
    sat e objPN2 ↔ ∃ y, DerSem RWB (npair (e 2) (npair (e 0) y)) ∧ DerSem RRed (numF y (e 1)) := by
  simp [objPN2, sat_derRed, sat_derWB, numF]

theorem sat_objPairAt (e : Nat → Nat) (k : Nat) : sat e (objPairAt k) ↔ e 0 = npair k (e 1) := by
  simp only [objPairAt, HA.Formula.pair, sat_eq, eval, eval_num]; exact pair_iff _ _ _
theorem sat_objPairAt0 (e : Nat → Nat) (k a : Nat) : sat e (objPairAt0 k a) ↔ e 0 = npair k a := by
  simp only [objPairAt0, HA.Formula.pair, sat_eq, eval, eval_num]; exact pair_iff _ _ _
theorem sat_objPairAt3 (e : Nat → Nat) : sat e objPairAt3 ↔ e 0 = npair (e 2) (e 1) := by
  simp only [objPairAt3, HA.Formula.pair, sat_eq, eval]; exact pair_iff _ _ _
theorem sat_objEqAt (e : Nat → Nat) : sat e objEqAt ↔ e 0 = e 1 := by
  simp [objEqAt, eval]
theorem sat_objSuccAt (e : Nat → Nat) : sat e objSuccAt ↔ e 0 = e 1 + 1 := by
  simp [objSuccAt, eval]
theorem sat_objZeroAt (e : Nat → Nat) : sat e objZeroAt ↔ e 0 = 0 := by
  simp [objZeroAt, eval]

end Sat

end PC
