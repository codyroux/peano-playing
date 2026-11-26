import PeanoPlaying.PfMain
import PeanoPlaying.PfMeaning

/-!
# HA does not prove uniform Σ₁ reflection

For an HA formula `φ` with one free variable `x` (variable `0`), the uniform reflection
principle `RFNof φ := ∀x. Pr(⌜φ(ẋ)⌝) ⊃ φ(x)`. The code `⌜φ⌝` is far too large to write as a
numeral, so `RFNof` describes it by a Σ₁ formula `IsCode_φ(c)` (derivability in the one-rule
table whose only fact is `⌜φ⌝`, as `FixK`), and `⌜φ(ẋ)⌝` by `Sub(c, x, f)` (the tables of
`CodeNormAt`):

  `RFNof φ := ∀x f c. IsCode_φ(c) ⊃ Sub(c, x, f) ⊃ Pr(f) ⊃ φ(x)`.

`sat_RFNof`: this means what it should. `HA_not_proves_RFNof_norm`: HA does not prove the
instance for the Σ₁ formula `∃n. Norm(x, n)`; hence `HA_not_proves_S1_reflection`: HA does not
prove the uniform Σ₁ reflection schema.

Proof: `tait` builds, uniformly in a typed `c`, a code `f` of `∃n. Norm(ċ, n)` with `Pr(f)`; the
bundle is strengthened by `IsCode(n)` for its code `n` of `∃m. Norm(x, m)` (`Bundle2`, true since
`FixK` and `KIs` determine `n`), so reflection applies and HA would prove normalization.
-/

namespace PC
open HA Rz Rz.DSL D PT
set_option maxRecDepth 20000

/-! ## The schema -/

/-- `c` is the code of `φ` (one dangling index): derivable in the one-rule table of `⌜φ⌝`. -/
@[simp] def IsCodeD (φ : HA.Formula) (c : T) (d : Nat) : HA.Formula :=
  HA.Formula.der (oneRule (codeOf 1 φ).toPT) (c d)

/-- `f` is the code `c` opened at the numeral code of `x`. -/
def SubD (c x f : T) : F := ∃ₕ t, NumCode (pv x) (pv t) ∧ₕ OpenClosed (pv c) (pv t) (pv f)

/-- **Uniform reflection for `φ`** (`x` is variable `0` of `φ`): `∀x f c. IsCode_φ(c) ⊃
Sub(c, x, f) ⊃ Pr(f) ⊃ φ(x)`. -/
def RFNof (φ : HA.Formula) : HA.Formula :=
  HA.Formula.all (HA.Formula.all (HA.Formula.all
    (HA.Formula.imp (IsCodeD φ (lv 2) 3) (HA.Formula.imp (SubD (lv 2) (lv 0) (lv 1) 3)
      (HA.Formula.imp (PrD (lv 1) 3) (φ.subst (fun k => HA.Tm.var (k + 2))))))))

/-! ## Meaning -/

theorem sat_oneCode (φ : HA.Formula) (e : Nat → Nat) (c : HA.Tm) :
    sat e (HA.Formula.der (oneRule (codeOf 1 φ).toPT) c) ↔ eval e c = (codeOf 1 φ).code := by
  rw [sat_der (oneRule _) (fun _ x => x = ptVal (codeOf 1 φ).toPT) (fun e => sat_oneRule (LF.toPT_cl _) e),
    LF.ptVal_toPT]
  constructor
  · exact derSem_one
  · intro h; rw [h]
    exact Der.sem (fun _ _ _ _ h => h) (Der.step (fun _ _ _ _ h => h) [] (by simp) rfl)

/-- `Sub` over abstract codes. -/
theorem sub_iff (N : LF) (x f : Nat) :
    (∃ t, DerSem RRC (_root_.npair 2 (_root_.npair x t)) ∧
        DerSem RPf (_root_.npair 4 (_root_.npair N.code (_root_.npair t f)))) ↔
      f = (N.op 0 (encT (fun _ => 0) 0 (Tm.num x))).code := by
  constructor
  · rintro ⟨t, hnc, hoc⟩
    have ht : t = (encT (fun _ => 0) 0 (Tm.num x)).code := nc_sound (fun _ => 0) hnc x t rfl
    rw [ht] at hoc
    exact (op_sound hoc).2.2 _ _ f rfl
  · intro hf
    rw [hf]
    exact ⟨_, nc_sem (fun _ => 0) x, Der.sem RPf.mono (oc_complete _ _ (num_closed _ x))⟩

theorem sat_PrD3 (e : Nat → Nat) : sat e (PrD (lv 1) 3) ↔ DerSem RPf (pfF 0 (e 1)) := by
  simp [PrD, sat_der _ _ sat_JustPf, pfF, sp]

/-- **`RFNof φ` means uniform reflection for `φ`**: for every `x`, if the code of `φ(ẋ)` is
provable then `φ(x)` holds. -/
theorem sat_RFNof (φ : HA.Formula) (e : Nat → Nat) :
    sat e (RFNof φ) ↔
      ∀ x, DerSem RPf (pfF 0 (codeOf 0 (φ.inst (Tm.num x))).code) → sat (scons x e) φ := by
  simp only [RFNof, sat_all, sat_imp, sat_PrD3, sat_subst, eval]
  simp only [IsCodeD, lv, sat_oneCode, SubD, NumCode, ncP, OpenClosed, ocP]
  simp only [fEx, fAnd, sat_ex, sat_and]
  fact_simp
  simp only [fDerRC, lv, sat_der _ _ sat_JustRC, eval, scons_succ, scons_zero, Nat.reduceSub]
  have hop : ∀ x, codeOf 0 (φ.inst (Tm.num x)) = (codeOf 1 φ).op 0 (encT (fun _ => 0) 0 (Tm.num x)) :=
    fun x => encF_inst0 _ _ _
  constructor
  · intro h x hx
    rw [hop] at hx
    exact h x _ _ rfl ((sub_iff _ x _).2 rfl) hx
  · intro h x f c hc hs hp
    subst hc
    have hf := (sub_iff _ x f).1 hs
    subst hf
    have := h x (by rw [hop]; exact hp)
    exact this

/-! ## The instance `∃n. Norm(x, n)` -/

theorem S1_objNormEx : S1 objNormEx := s1Check_sound _ (by decide)

/-- The instance, in the DSL. -/
def RFN2 : HA.Formula :=
  (∀ₕ x f c, IsCodeD objNormEx c →ₕ SubD c x f →ₕ PrD f →ₕ ∃ₕ n, NormD x n) 0

set_option maxHeartbeats 50000000 in
theorem objNormEx_sub : objNormEx.subst (fun k => HA.Tm.var (k + 2)) = (∃ₕ n, NormD (lv 0) n) 3 := by
  simp only [objNormEx, NormD_eq, wnP, numP]
  s_simp
  trace_state
  sorry

theorem rfnof_norm_eq : RFNof objNormEx = RFN2 := by
  simp only [RFNof, objNormEx_sub]; rfl

/-! ## The strengthened bundle -/

/-- `Bundle` and: the code `n` of `∃m. Norm(x, m)` satisfies `IsCode`. -/
def Bundle2 : HA.Formula := (∃ₕ K n ap fs sn cl sb wh, FixK K ∧ₕ TFacts K n ap fs sn cl sb wh ∧ₕ
  FFacts K n ap fs sn cl sb wh ∧ₕ FFacts2 K n ap fs sn cl sb wh ∧ₕ FFacts3 K n ap fs sn cl sb wh ∧ₕ
  FFacts4 K n ap fs sn cl sb wh ∧ₕ FFacts5 K n ap fs sn cl sb wh ∧ₕ FFacts6 K n ap fs sn cl sb wh ∧ₕ
  IsCodeD objNormEx n) 0

macro_rules
  | `(tactic| r_simp) => `(tactic| ((try simp (config := {maxSteps := 10000000}) only [CongFacts, RXF, ProjCong, TFacts, Rel1F, SbR1, FundOK, PairAtF, Base1H, RelImpH, PairAt0F, Rel0F, SbR0, Base0H, FFacts, Rel2F, PairAt3F, SbR2, Cons2H, HPfH, HPsH, FFacts2, ClR1H, Rel2C, ClR2aH, ClR2bH, EqAtF, SuccAtF, SbV0H, SbVSH, LcwH, FFacts3, LamF, LamSbH, SubLemH, ClLamH, BetaH, FFacts4, ZeroAtF, WB0H, WBSH, NumZH, RectZH, NumSH, RectTotH, RectSH, NumClH, NumRedH, RectClH, NormE1H, NormE2H, NormE3H, WBCH, Rel3F, Rel3C, SbR3, Cons3H, ClR3aH, ClR3bH, ClR3cH, FFacts5, OkCtx, ShZH, ShUH, ShBH, ShLH, ShRH, ShV0H, ShVSH, ShClH, ShOK, ShCtx, FFacts6, Bundle, CodeNormAtD, FixK, TypedD_eq, PrD_eq, NormD_eq, wnP, numP, Bundle2, IsCodeD, SubD, RFN2, SbE1H, SbE2aH, SbE2bH, LamE0H, LamE1H, PhiE1H, PhiE2H, SbE3aH, SbE3bH, SbE3cH]); s_simp; (try simp only [fDerK, fDerRH, lv, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.zero_sub])))

set_option maxHeartbeats 50000000 in
theorem S1_Bundle2 : S1 Bundle2 := by
  r_simp
  repeat' (first | exact S1_der S1_JustPf _ | exact S1_der S1_JustLC _ | exact S1_der S1_JustSU _ | exact S1_der S1_JustRC _ | exact S1_der S1_JustK _ | exact S1_der (S1_fIsF (lv 3) _ 4) _ | exact S1_pair _ _ _ | exact S1.eq _ _ | apply S1.ex | apply S1.and)

set_option maxHeartbeats 50000000 in
theorem Bundle2_subst (σ : Nat → HA.Tm) : Bundle2.subst σ = Bundle2 := by
  r_simp; ha_simp

/-- **`Bundle2` is true**: in `Bundle`, `FixK` and `KIs` make `n` the code of `∃m. Norm(x, m)`. -/
theorem bundle2_true (hT : sat (fun _ => 0) Bundle) : sat (fun _ => 0) Bundle2 := by
  simp only [Bundle, Bundle2, fEx, fAnd, sat_ex, sat_and] at hT ⊢
  obtain ⟨K, n, ap, fs, sn, cl, sb, wh, hK, hTF, h1, h2, h3, h4, h5, h6⟩ := hT
  refine ⟨K, n, ap, fs, sn, cl, sb, wh, hK, hTF, h1, h2, h3, h4, h5, h6, ?_⟩
  simp only [FixK, fDerK, sat_derK, lv, eval, scons_succ, scons_zero, Nat.reduceSub, ptVal_kPT] at hK
  simp only [TFacts, fEx, fAnd, sat_ex, sat_and] at hTF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hKI, -⟩ := hTF
  simp only [KIs, kP] at hKI
  simp only [buildF, fIsF, fEx, fAnd, fEq, letPF, fPF, sat_ex, sat_and, sat_eq, sat_pairF, eval, eval_lv, tN,
    tS, tZ, Nat.reduceSub, Nat.reduceAdd, scons_succ, scons_zero, exists_eq_left] at hKI
  try simp only [lv, eval, scons_succ, scons_zero, Nat.reduceSub, Nat.reduceAdd] at hKI
  simp only [IsCodeD, lv, sat_oneCode, eval, scons_succ, scons_zero, Nat.reduceSub]
  rw [hK] at hKI
  simp only [kC, sp] at hKI
  exact (npair_inj hKI).1.symm

theorem bundle2_of (hT : sat (fun _ => 0) Bundle) : [] ⊢ₕ Bundle2 := by
  have h := s1_complete S1_Bundle2 (fun _ => 0) (bundle2_true hT)
  rwa [Bundle2_subst] at h

/-! ## Tait with the code of the statement -/

section
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
theorem sub_intro : [] ⊢ₕ (∀ₕ n t c f, NumCode (pv c) (pv t) →ₕ OpenClosed (pv n) (pv t) (pv f) →ₕ
    SubD n c f) 0 := by
  r_simp; ha_intros
  -- f=0 c=1 t=2 n=3
  refine Proves.exI (t := var 2) ?_; ha_simp
  apply Proves.andI
  all_goals ha_hyp

set_option maxHeartbeats 50000000 in
/-- **Formalized Tait**, with the code of `∃m. Norm(x, m)`: for typed `c`, some `f` with `Pr(f)`
is `n` opened at `ċ`, where `IsCode(n)`. -/
theorem tait2_of (hB : [] ⊢ₕ Bundle2) : [] ⊢ₕ (∀ₕ c,
    TypedD c →ₕ ∃ₕ f n, IsCodeD objNormEx n ∧ₕ SubD n c f ∧ₕ PrD f) 0 := by
  r_simp; ha_intros
  -- c=0
  s_have hB
  s_open 8
  -- wh=0 sb=1 cl=2 sn=3 fs=4 ap=5 n=6 K=7 c=8
  s_use tait_core at [var 7, var 6, var 5, var 4, var 3, var 2, var 1, var 0]
  s_ihk 0 [var 8]
  s_open 2
  -- t=0 f=1 wh=2 sb=3 cl=4 sn=5 fs=6 ap=7 n=8 K=9 c=10
  s_use sub_intro at [var 8, var 0, var 10, var 1]
  refine Proves.exI (t := var 1) ?_; ha_simp
  refine Proves.exI (t := var 8) ?_; ha_simp
  trace_state
  repeat' apply Proves.andI
  all_goals ha_hyp

set_option maxHeartbeats 50000000 in
/-- `RFNof (∃n. Norm(x, n)) ⊃ ∀c ∃m. Typed(c) ⊃ Norm(c, m)`. -/
theorem rfnof_norm_d (hB : [] ⊢ₕ Bundle2) : [] ⊢ₕ ((fun _ => RFN2) →ₕ
    ∀ₕ c, ∃ₕ m, TypedD c →ₕ NormD c m) 0 := by
  r_simp; ha_intros
  -- c=0
  s_use typed_dec_d at [var 0, zero]
  apply Proves.orL
  · s_use (tait2_of hB) at [var 0]
    s_open 2
    -- n=0 f=1 c=2
    s_ihk 0 [var 2, var 1, var 0]
    trace_state
    s_open 1
    refine Proves.exI (t := var 0) ?_; ha_simp
    apply Proves.impI; try ha_simp
    ha_hyp
  · refine Proves.exI (t := zero) ?_; ha_simp
    apply Proves.impI; try ha_simp
    exact Proves.botE (Proves.impE (#h 1) (#h 0))

end

/-! ## The theorems -/

/-- **HA does not prove uniform reflection for `∃n. Norm(x, n)`.** -/
theorem HA_not_proves_RFNof_norm : ¬ HA.Proves [] (RFNof objNormEx) := fun h =>
  HA_not_proves_normalization
    (Proves.impE (rfnof_norm_d (bundle2_of (bundle_true_of fixed_lemmas))) (rfnof_norm_eq ▸ h))

/-- **HA does not prove the uniform Σ₁ reflection schema**: not every instance `RFNof φ`, for `φ`
a Σ₁ formula with only variable `0` free, is provable. -/
theorem HA_not_proves_S1_reflection :
    ¬ (∀ φ : HA.Formula, S1 φ → fmBnd 1 φ = true → HA.Proves [] (RFNof φ)) := fun h =>
  HA_not_proves_RFNof_norm (h objNormEx S1_objNormEx objNormEx_bnd)

end PC
