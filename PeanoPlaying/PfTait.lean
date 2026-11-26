import PeanoPlaying.PfTabA
import PeanoPlaying.NoNorm
import PeanoPlaying.TypedDec

/-!
# Formalized Tait, and `HA ⊬ RFN`

The plan, top-down; `HA_not_proves_RFN_of` gives the theorem from the truth of the bundle
(`bundle_true_of`, `PfBundle.lean`), and `PfMain.lean` assembles it.

**Statement.** `RFN := ∀x f. CodeNormAt(x, f) ⊃ Pr(f) ⊃ ∃n. Norm(x, n)`, with
`CodeNormAt(x, f)`: `f` is the code of `∃n. Norm(ẋ, n)` (`ẋ` the numeral of `x`).
If `HA ⊢ RFN` then, with `tait`, `HA ⊢ ∀c. Typed(c) ⊃ ∃n. Norm(c, n)`, and with
`typed_dec`, `HA ⊢ NormStmt`, contradicting `HA_not_proves_normalization`.

**`tait`** (`HA ⊢ ∀c. Typed(c) ⊃ ∃f. CodeNormAt(c, f) ∧ Pr(f)`): inside HA, by
induction on the typing derivation, build a coded HA proof of `Red_nat(ċ)`.
1. *Fixed codes.* The object formulas `Norm`, `App`, `Fst`, `Snd`, `Closed`,
   `Sb`, `Wh` with dangling indices, packed in `K` (`kC`). Their codes are far
   too large to write, so `K` is only ever described by the Σ₁ chain `FixK`.
2. *Code tables* (`PfRC.lean`, generated; facts in `PfTaitBasic.lean`): `RedCode K A ρ` (`Red_A`),
   `FundCode K G C φ` (`F_{G,C}`), `NumCode x t` (numerals).
3. *Bundle.* One true Σ₁ sentence: some `K` satisfies `FixK` and `TFacts`
   (`PfRx3.lean`: local closure of the fixed codes, and derivability of the
   fixed object-level lemmas with their renamed occurrences). Proved by `s1_complete`.
4. *Generic proof building* (`PfTaitBasic.lean`, done). Fresh-parameter `∀I`/`∃E`,
   `∀E` at closed terms, local closure preserved by opening.
5. *Reducibility facts.* Closure under weak-head expansion (`red_expand`, done:
   `PfRx*.lean`), as a derived rule over any context, by induction on the type.
6. *Fundamental lemma.* One lemma per typing rule (`fund_*`), then `fund` by
   induction on the term.
7. *Glue.* `tait`, then `rfn_norm`, then the theorem.
-/

namespace PC
open HA Rz Rz.DSL D PT

/-! ## 1. Fixed object formulas and their codes

Free de Bruijn variables become the dangling indices of the codes (`encF _ d`). -/

/-- Derivability in the reduction table, as in `Norm`. -/
def fDerRed (f : T) : F := fDer JustRed f

/-- `∃m. Norm(x0, m)`: `Red_nat`. -/
def objNormEx : HA.Formula := (∃ₕ m, NormD (lv 0) m) 1
/-- `x0 = ⟨1, ⟨x2, x1⟩⟩`: `x0` is the application of `x2` to `x1`. -/
def objApp : HA.Formula := (fIs (lv 2) (pp (pn 1) (pp (pv (lv 0)) (pv (lv 1))))) 3
/-- `x0 = ⟨7, x1⟩`, `x0 = ⟨8, x1⟩`: the projections of `x1`. -/
def objFst : HA.Formula := (fIs (lv 1) (pp (pn 7) (pv (lv 0)))) 2
def objSnd : HA.Formula := (fIs (lv 1) (pp (pn 8) (pv (lv 0)))) 2
/-- `x0` codes a closed term: shifting it changes nothing. -/
def objClosed : HA.Formula := (build (shP (pn 0) (pn 1) (pv (lv 0)) (pv (lv 0))) fDerRed) 1
/-- `x0` is `x2` with variable `0` replaced by `x1`. -/
def objSb : HA.Formula := (build (sbP (pn 0) (pv (lv 0)) (pv (lv 1)) (pv (lv 2))) fDerRed) 3
/-- `x1` weak-head reduces to `x0` in one step. -/
def objWh : HA.Formula := (build (whP (pv (lv 0)) (pv (lv 1))) fDerRed) 2

/-- The code of a formula with `d` dangling indices. -/
def codeOf (d : Nat) (φ : HA.Formula) : LF := encF (fun _ => 0) d φ

-- Code trees as `PT` patterns: `LT.toPT`, `LF.toPT` (`PfTabA.lean`).

/-- The pack of fixed codes, as a pattern. -/
def kPT : PT :=
  kP (codeOf 1 objNormEx).toPT (codeOf 3 objApp).toPT (codeOf 2 objFst).toPT
    (codeOf 2 objSnd).toPT (codeOf 1 objClosed).toPT (codeOf 3 objSb).toPT (codeOf 2 objWh).toPT

/-! ## 3. The bundle -/

/-- The one-rule table of `FixK`: the fact `x` (rule variable `3`) is the code pack `kPT`. -/
def JustK : HA.Formula := fIsF (lv 3) kPT 4

/-- Derivability in `JustK`. -/
@[simp] def fDerK (f : T) : F := fun d => HA.Formula.der JustK (f d)

/-- `K` is the pack of fixed codes, as a derivability atom in the table `JustK` (its
only derivable fact is the code of `kPT`). As a `der` atom it commutes with
substitution (`Formula.der_subst`), so `kPT` is never unfolded. -/
def FixK (K : T) : F := fDerK K

/-- The value of the code pack: `kC` of the seven codes. -/
theorem ptVal_kPT : ptVal kPT = kC (codeOf 1 objNormEx).code (codeOf 3 objApp).code (codeOf 2 objFst).code
    (codeOf 2 objSnd).code (codeOf 1 objClosed).code (codeOf 3 objSb).code (codeOf 2 objWh).code := by
  simp only [kPT, kP, ptVal, LF.ptVal_toPT]; rfl

theorem kPT_cl : ptCl kPT := by
  simp only [kPT, kP, ptCl, LF.toPT_cl, and_self]

/-- **`FixK` is true** of the code pack. -/
theorem fixK_true (e : Nat → Nat) (K : T) (d : Nat) (hK : eval e (K d) = ptVal kPT) : sat e (FixK K d) :=
  der_one kPT_cl e (K d) hK

/-- **The bundle**: one true Σ₁ sentence. -/
def Bundle : HA.Formula := (∃ₕ K n ap fs sn cl sb wh, FixK K ∧ₕ TFacts K n ap fs sn cl sb wh ∧ₕ FFacts K n ap fs sn cl sb wh ∧ₕ FFacts2 K n ap fs sn cl sb wh ∧ₕ FFacts3 K n ap fs sn cl sb wh ∧ₕ FFacts4 K n ap fs sn cl sb wh ∧ₕ FFacts5 K n ap fs sn cl sb wh ∧ₕ FFacts6 K n ap fs sn cl sb wh) 0

-- The truth of the bundle is `bundle_true_of` (`PfBundle.lean`), from the HA proofs of
-- the fixed lemmas (`FixedLemmas`); the glue below takes it as a hypothesis.

/-! ## 2, 4. Code tables and generic proof building: see `PfTaitBasic.lean`

(`numCode_tot`, `numCode_closed`, `redCode_tot`, `redCode_lc`, `fundCode_lc`,
`open_lc`, `deriv_allI`, `deriv_exE`, `deriv_allE`, all proved.) -/

/-! ## 5. Reducibility is closed under weak-head expansion -/

/-- `Red_A` is closed under weak-head expansion, as a derived rule (`RXF`): from
`G ⊢ t ⟶wh r` and `G ⊢ Red_A(r)`, `G ⊢ Red_A(t)`, for closed `t, r` and any `G`. -/
theorem red_expand : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh A ρ,
    TFacts K n ap fs sn cl sb wh →ₕ RedCode (pv K) (pv A) (pv ρ) →ₕ RXF (pv wh) (pv ρ)) 0 :=
  red_expand_rx

/-! ## 6. The fundamental lemma

`FundOK K G a C` (`PfFund2.lean`): for the code `φ` of `F_{G,C}`, opened at the
numeral of `a`, the result is derivable. Done (`PfFund*.lean`, from the fixed
facts `FFacts`): `fund_zero`, `fund_succ`, `fund_fst` (premise `OkH B`),
`fund_snd` (premise `OkH A`), and (`FFacts2`) `fund_app` (premise `OkH A`), `fund_pair`, (`FFacts3`) `fund_var`,
(`FFacts4`) `fund_lam`, and (`FFacts5`, `PfRect*.lean`) `fund_rect`.

**`fund`** (`PfFundAll.lean`, done): in an OK context (`OkCtx G`: every type of
`G` is a type), `TyH G a C` gives `FundOK K G a C`. Strong induction on the term
(`fund_gen`) by `ty_inv_all`; the `OkH` premises come from `ty_ok`. `tait` uses
it at `G = []` (`okctx_nil`). -/

/-! ## 7. The statement and the glue -/

/-- `f` is the code of `∃n. Norm(ẋ, n)`. -/
def CodeNormAtD (x f : T) : F :=
  ∃ₕ K n ap fs sn cl sb wh t,
    FixK K ∧ₕ KIs K n ap fs sn cl sb wh ∧ₕ NumCode (pv x) (pv t) ∧ₕ OpenClosed (pv n) (pv t) (pv f)

-- `CodeNormAt` means what it should: `codeNormAt_spec` (`PfMeaning.lean`).

/-- `Typed` with folded pairing. -/
theorem TypedD_eq (c : T) : TypedD c = TyH (pn 0) (pv c) (pn 0) := by
  funext d
  simp [TypedD, fDer, fRule, ruleσ_eq, TyH, fDerH, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

/-- `Pr` with folded pairing. -/
theorem PrD_eq (x : T) : PrD x = Deriv (pn 0) (pv x) := by
  funext d
  simp [PrD, Deriv, fDerP, HA.Formula.pair, fP, D.pfP]

macro_rules
  | `(tactic| r_simp) => `(tactic| ((try simp (config := {maxSteps := 10000000}) only [CongFacts, RXF, ProjCong, TFacts, Rel1F, SbR1, SbE1H, FundOK, PairAtF, Base1H, RelImpH, PairAt0F, Rel0F, SbR0, Base0H, FFacts, Rel2F, PairAt3F, SbR2, Cons2H, HPfH, HPsH, FFacts2, ClR1H, Rel2C, ClR2aH, ClR2bH, SbE2aH, SbE2bH, EqAtF, SuccAtF, SbV0H, SbVSH, LcwH, FFacts3, LamF, LamSbH, SubLemH, ClLamH, BetaH, LamE0H, LamE1H, PhiE1H, PhiE2H, FFacts4, ZeroAtF, WB0H, WBSH, NumZH, RectZH, NumSH, RectTotH, RectSH, NumClH, NumRedH, RectClH, NormE1H, NormE2H, NormE3H, WBCH, Rel3F, Rel3C, SbR3, Cons3H, SbE3aH, SbE3bH, SbE3cH, ClR3aH, ClR3bH, ClR3cH, FFacts5, OkCtx, ShZH, ShUH, ShBH, ShLH, ShRH, ShV0H, ShVSH, ShClH, ShOK, ShCtx, FFacts6, Bundle, CodeNormAtD, FixK, TypedD_eq, PrD_eq]); s_simp; (try simp only [fDerK, lv, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.zero_sub])))

section
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 20000

theorem S1_JustK : S1 JustK := S1_fIsF _ _ _

theorem S1_pair (a b c : Tm) : S1 (Formula.pair a b c) := .eq _ _

set_option maxHeartbeats 50000000 in
/-- **The bundle is Σ₁.** -/
theorem S1_Bundle : S1 Bundle := by
  r_simp
  repeat' (first | exact S1_der S1_JustPf _ | exact S1_der S1_JustLC _ | exact S1_der S1_JustSU _ | exact S1_der S1_JustRC _ | exact S1_der S1_JustK _ | exact S1_pair _ _ _ | exact S1.eq _ _ | apply S1.ex | apply S1.and)

set_option maxHeartbeats 50000000 in
/-- The bundle is a sentence. -/
theorem Bundle_subst (σ : Nat → HA.Tm) : Bundle.subst σ = Bundle := by
  r_simp; ha_simp

/-- **The bundle**, by Σ₁-completeness from its truth. -/
theorem bundle_of (hT : sat (fun _ => 0) Bundle) : [] ⊢ₕ Bundle := by
  have h := s1_complete S1_Bundle (fun _ => 0) hT
  rwa [Bundle_subst] at h

set_option maxHeartbeats 4000000 in
/-- Introduction of `CodeNormAt`. -/
theorem cn_intro : [] ⊢ₕ (∀ₕ K n ap fs sn cl sb wh t c f,
    FixK K →ₕ KIs K n ap fs sn cl sb wh →ₕ NumCode (pv c) (pv t) →ₕ OpenClosed (pv n) (pv t) (pv f) →ₕ CodeNormAtD c f) 0 := by
  r_simp; ha_intros
  -- f=0 c=1 t=2 wh=3 sb=4 cl=5 sn=6 fs=7 ap=8 n=9 K=10
  refine Proves.exI (t := var 10) ?_; ha_simp
  refine Proves.exI (t := var 9) ?_; ha_simp
  refine Proves.exI (t := var 8) ?_; ha_simp
  refine Proves.exI (t := var 7) ?_; ha_simp
  refine Proves.exI (t := var 6) ?_; ha_simp
  refine Proves.exI (t := var 5) ?_; ha_simp
  refine Proves.exI (t := var 4) ?_; ha_simp
  refine Proves.exI (t := var 3) ?_; ha_simp
  refine Proves.exI (t := var 2) ?_; ha_simp
  repeat' apply Proves.andI
  all_goals ha_hyp

set_option maxHeartbeats 50000000 in
/-- **Formalized Tait**: HA proves that every typed term has a coded proof of
its normalization. From `bundle` and `tait_core` (`fund` at the empty context and type
`nat`, with `Closed(c̄)` from `sh_gen`). -/
theorem tait_of (hB : [] ⊢ₕ Bundle) : [] ⊢ₕ (∀ₕ c,
    TypedD c →ₕ ∃ₕ f, CodeNormAtD c f ∧ₕ PrD f) 0 := by
  r_simp; ha_intros
  -- c=0
  s_have hB
  s_open 8
  -- wh=0 sb=1 cl=2 sn=3 fs=4 ap=5 n=6 K=7 c=8
  s_use tait_core at [var 7, var 6, var 5, var 4, var 3, var 2, var 1, var 0]
  s_ihk 0 [var 8]
  s_open 2
  -- t=0 f=1 wh=2 sb=3 cl=4 sn=5 fs=6 ap=7 n=8 K=9 c=10
  s_use cn_intro at [var 9, var 8, var 7, var 6, var 5, var 4, var 3, var 2, var 0, var 10, var 1]
  refine Proves.exI (t := var 1) ?_; ha_simp
  apply Proves.andI
  · ha_hyp
  · ha_hyp

end

/-- **Uniform reflection for normalization.** -/
def RFN : HA.Formula := (∀ₕ x f, CodeNormAtD x f →ₕ PrD f →ₕ ∃ₕ n, NormD x n) 0

/-- Derivability in the reduction table, as a `der` atom. -/
@[simp] def fDerRH (f : T) : F := fun d => HA.Formula.der JustRed (f d)

/-- `Norm` with folded pairing and `der` atoms. -/
theorem NormD_eq (c m : T) : NormD c m =
    fEx fun y => fAnd (buildF (wnP (pv c) (pv y)) fDerRH) (buildF (numP (pv y) (pv m)) fDerRH) := by
  funext d
  simp [NormD, fDer, fRule, ruleσ_eq, fDerRH, HA.Formula.der, HA.Formula.tab,
    HA.Formula.fe, HA.Formula.rule, HA.Formula.lt, HA.Formula.beta, HA.Formula.mod,
    HA.Formula.pair, fP, fBeta, lv, HA.Tm.lift, HA.Tm.subst]

/-- `typed_dec` in the DSL. -/
theorem typed_dec_d : [] ⊢ₕ (∀ₕ c _m, TypedD c ∨ₕ fNot (TypedD c)) 0 := typed_dec

macro_rules
  | `(tactic| r_simp) => `(tactic| ((try simp (config := {maxSteps := 10000000}) only [CongFacts, RXF, ProjCong, TFacts, Rel1F, SbR1, FundOK, PairAtF, Base1H, RelImpH, PairAt0F, Rel0F, SbR0, Base0H, FFacts, Rel2F, PairAt3F, SbR2, Cons2H, HPfH, HPsH, FFacts2, ClR1H, Rel2C, ClR2aH, ClR2bH, EqAtF, SuccAtF, SbV0H, SbVSH, LcwH, FFacts3, LamF, LamSbH, SubLemH, ClLamH, BetaH, FFacts4, ZeroAtF, WB0H, WBSH, NumZH, RectZH, NumSH, RectTotH, RectSH, NumClH, NumRedH, RectClH, NormE1H, NormE2H, NormE3H, WBCH, Rel3F, Rel3C, SbR3, Cons3H, ClR3aH, ClR3bH, ClR3cH, FFacts5, OkCtx, ShZH, ShUH, ShBH, ShLH, ShRH, ShV0H, ShVSH, ShClH, ShOK, ShCtx, FFacts6, Bundle, CodeNormAtD, FixK, TypedD_eq, PrD_eq, NormD_eq, wnP, numP]); s_simp; (try simp only [fDerK, fDerRH, lv, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.zero_sub])))

section
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 20000

set_option maxHeartbeats 50000000 in
/-- `RFN ⊃ ∀c ∃m. Typed(c) ⊃ Norm(c, m)`, in the DSL: by `typed_dec`; if `c` is typed,
`tait` and `RFN` give `∃n. Norm(c, n)`; otherwise any `m` will do. -/
theorem rfn_norm_d (hB : [] ⊢ₕ Bundle) : [] ⊢ₕ ((∀ₕ x f, CodeNormAtD x f →ₕ PrD f →ₕ ∃ₕ n, NormD x n) →ₕ
    ∀ₕ c, ∃ₕ m, TypedD c →ₕ NormD c m) 0 := by
  r_simp; ha_intros
  -- c=0
  s_use typed_dec_d at [var 0, zero]
  apply Proves.orL
  · s_use (tait_of hB) at [var 0]
    s_open 1
    -- f=0 c=1
    s_ihk 0 [var 1, var 0]
    s_open 1
    -- n=0 f=1 c=2
    refine Proves.exI (t := var 0) ?_; ha_simp
    apply Proves.impI; try ha_simp
    ha_hyp
  · refine Proves.exI (t := zero) ?_; ha_simp
    apply Proves.impI; try ha_simp
    exact Proves.botE (Proves.impE (#h 1) (#h 0))

end

/-- From `RFN` and `tait`, `∀c. Typed(c) ⊃ ∃n. Norm(c, n)`; `typed_dec` moves
the `∃n` out. -/
theorem rfn_norm (hB : [] ⊢ₕ Bundle) : [] ⊢ₕ (RFN ⊃ NormStmt) := rfn_norm_d hB

/-- **HA does not prove uniform reflection for normalization**, given the truth of
the bundle (`bundle_true_of`; the final theorem is in `PfMain.lean`). -/
theorem HA_not_proves_RFN_of (hT : sat (fun _ => 0) Bundle) : ¬ ([] ⊢ₕ RFN) := fun h =>
  HA_not_proves_normalization (Proves.impE (rfn_norm (bundle_of hT)) h)

end PC
