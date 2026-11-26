import PeanoPlaying.PfTait

/-!
# Tools for assembling the truth of the bundle (stage E)

Used by the generated `PfBundle.lean` (`scripts/genbundle.py`).

* witnesses: the codes `cd d φ` of the object formulas, `numCd k` (numerals),
  `ptVal kPT` (the pack);
* shape atoms (`EqAtF`, `PairAtF`, `KIs`, raw `fIsF`, …): `shape_simp`, rewrite
  the values, `shape_close` (symbolic unfolding of the codes);
* table facts: `nc_sem`, `lcf_encF_d`, `pr_complete`;
* Horn facts: the generated `X_true`, moved to their place by `sat_of_subst`
  (the occurrence is the canonical one under a `Tm.scons` renaming, `…_at`).

**Kernel pitfall.** The kernel must never compare a concrete code `cd d φ` with a
term of a different shape: it would unfold the code and evaluate the Cantor
pairings. So every per-conjunct lemma is stated over an *abstract* environment
`E` with hypotheses `E i = value`, the actual values come from an environment
reading lemma proved for generic values, and shapes are closed by rewriting.
-/

namespace PC
open HA Rz Rz.DSL D PT

set_option maxRecDepth 100000

/-- Move a fact proved at canonical variables to its place. -/
theorem sat_of_subst {e : Nat → Nat} {ψ φ : HA.Formula} (σ : Nat → HA.Tm) (h : ψ = φ.subst σ)
    (hφ : sat (fun k => eval e (σ k)) φ) : sat e ψ := by
  rw [h, sat_subst]; exact hφ

/-! ## No stray variables in the fixed codes of `K` -/

theorem objNormEx_bnd : fmBnd 1 objNormEx = true := by decide
theorem objApp_bnd : fmBnd 3 objApp = true := by decide
theorem objFst_bnd : fmBnd 2 objFst = true := by decide
theorem objSnd_bnd : fmBnd 2 objSnd = true := by decide
theorem objClosed_bnd : fmBnd 1 objClosed = true := by decide
theorem objSb_bnd : fmBnd 3 objSb = true := by decide
theorem objWh_bnd : fmBnd 2 objWh = true := by decide

/-- Below its bound, the depth of `encF` does not matter. -/
theorem encT_lift_d (ρ : Nat → Nat) (j : Nat) : ∀ (t : HA.Tm) (d : Nat), tmBnd d t = true →
    encT ρ (d + j) t = encT ρ d t
  | .var k, d, h => by
    simp only [tmBnd, decide_eq_true_eq] at h; simp [encT, h, show k < d + j by omega]
  | .zero, _, _ => rfl
  | .succ t, d, h => by simp only [tmBnd] at h; simp [encT, encT_lift_d ρ j t d h]
  | .add t u, d, h => by
    simp only [tmBnd, Bool.and_eq_true] at h; simp [encT, encT_lift_d ρ j t d h.1, encT_lift_d ρ j u d h.2]
  | .mul t u, d, h => by
    simp only [tmBnd, Bool.and_eq_true] at h; simp [encT, encT_lift_d ρ j t d h.1, encT_lift_d ρ j u d h.2]

theorem encF_lift_d (ρ : Nat → Nat) (j : Nat) : ∀ (φ : HA.Formula) (d : Nat), fmBnd d φ = true →
    encF ρ (d + j) φ = encF ρ d φ
  | .eq t u, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encT_lift_d ρ j t d h.1, encT_lift_d ρ j u d h.2]
  | .bot, _, _ => rfl
  | .and φ ψ, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encF_lift_d ρ j φ d h.1, encF_lift_d ρ j ψ d h.2]
  | .or φ ψ, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encF_lift_d ρ j φ d h.1, encF_lift_d ρ j ψ d h.2]
  | .imp φ ψ, d, h => by
    simp only [fmBnd, Bool.and_eq_true] at h; simp [encF, encF_lift_d ρ j φ d h.1, encF_lift_d ρ j ψ d h.2]
  | .ex φ, d, h => by
    simp only [fmBnd] at h
    simp only [encF, show d + j + 1 = (d + 1) + j by omega, encF_lift_d ρ j φ (d + 1) h]
  | .all φ, d, h => by
    simp only [fmBnd] at h
    simp only [encF, show d + j + 1 = (d + 1) + j by omega, encF_lift_d ρ j φ (d + 1) h]

/-- `Red_nat` under one more binder (in the code of `Ln`). -/
theorem encF_NormEx2 (ρ : Nat → Nat) : encF ρ 2 objNormEx = encF ρ 1 objNormEx :=
  encF_lift_d ρ 1 objNormEx 1 objNormEx_bnd

/-- The code of the numeral `k`. -/
abbrev numCd (k : Nat) : Nat := (encT (fun _ => 0) 0 (HA.Tm.num k)).code

/-- Unfold a component conjunct (shape atoms, table atoms) to its semantic content. -/
macro "shape_simp" : tactic => `(tactic| (
  try simp only [EqAtF, SuccAtF, ZeroAtF, PairAtF, PairAt0F, PairAt3F, NumCode, KIs, kP, fDerRC, ncP, bvP, zP, sP,
    aP, mP, eqP, allP, sat_der _ _ sat_JustRC]
  fact_simp
  try simp only [fDerRC, sat_der _ _ sat_JustRC]
  try fact_simp))

/-- Unfold concrete codes to `npair` trees, symbolically (the kernel must not
evaluate Cantor pairings). -/
macro "code_simp" : tactic => `(tactic| simp only [cd, numCd, objEqAt, objSuccAt, objZeroAt, objPairAt, objPairAt0,
  objPairAt3, HA.Formula.pair, HA.Tm.num, encF, encT, LF.code, LT.code, sp, Nat.reduceLT, Nat.reduceSub,
  Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl, Nat.not_lt_zero, decide_true, decide_false, encF_NormEx2])

/-- Close a shape fact (after `shape_simp` and rewriting the values). -/
macro "shape_close" : tactic => `(tactic| (
  (try simp only [exists_and_left, exists_eq_left])
  (try code_simp)))

macro "sc_simp" : tactic => `(tactic| simp only [eval, Tm.scons])

end PC
