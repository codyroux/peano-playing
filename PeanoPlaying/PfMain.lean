import PeanoPlaying.PfD7
import PeanoPlaying.PfD8
import PeanoPlaying.PfMeaning

/-!
# `HA ⊬ RFN`

The final theorem. `fixed_lemmas` collects the HA proofs (stage D, `PfD1`–`PfD8`) of
the 80 fixed object-level lemmas `F_C_L` listed in `FixedLemmas` (`PfBundle.lean`).
From them, `bundle_true_of` gives the truth of the bundle,
and `HA_not_proves_RFN_of` (`PfTait.lean`) the theorem. `RFN` is the intended
principle: `codeNormAt_spec` (`PfMeaning.lean`).
-/

namespace PC
open HA Rz

/-- HA proves each fixed lemma. -/
theorem fixed_lemmas : FixedLemmas :=
  ⟨d_TFacts_Ln,
  d_TFacts_La,
  d_TFacts_Lf,
  d_TFacts_Ls,
  d_TFacts_Lc,
  d_TFacts_Lcf,
  d_TFacts_Lcs,
  d_FFacts_Le4,
  d_FFacts_Le7,
  d_FFacts_Le8,
  d_FFacts_Lr3,
  d_FFacts_Lb3,
  d_FFacts_Lr4,
  d_FFacts_Lb4,
  d_FFacts_Lc4,
  d_FFacts_Lr7,
  d_FFacts_Li7,
  d_FFacts_Lc7,
  d_FFacts_Lr8,
  d_FFacts_Li8,
  d_FFacts_Lc8,
  d_FFacts2_Lh1,
  d_FFacts2_Lr1,
  d_FFacts2_Lh6,
  d_FFacts2_Lr6,
  d_FFacts2_Lpf,
  d_FFacts2_Lps,
  d_FFacts2_Lca1,
  d_FFacts2_Lcb1,
  d_FFacts2_Lca6,
  d_FFacts2_Lcb6,
  d_FFacts2_Lea1,
  d_FFacts2_Leb1,
  d_FFacts2_Lea6,
  d_FFacts2_Leb6,
  d_FFacts3_Lw,
  d_FFacts3_Lv0,
  d_FFacts3_LvS,
  d_FFacts4_Lh2,
  d_FFacts4_Ll0,
  d_FFacts4_Ll1,
  d_FFacts4_Lp1,
  d_FFacts4_Lp2,
  d_FFacts4_Lls,
  d_FFacts4_Lsl,
  d_FFacts4_Lcl,
  d_FFacts4_Lbt,
  d_FFacts5_Lnz,
  d_FFacts5_Lrz,
  d_FFacts5_Lns,
  d_FFacts5_Lrt,
  d_FFacts5_Lrs,
  d_FFacts5_Lnc,
  d_FFacts5_Lnr,
  d_FFacts5_Lrc,
  d_FFacts5_L0,
  d_FFacts5_Lsw,
  d_FFacts5_L1,
  d_FFacts5_L2,
  d_FFacts5_L3,
  d_FFacts5_Lwc,
  d_FFacts5_Lh5,
  d_FFacts5_Lr5,
  d_FFacts5_Lca,
  d_FFacts5_Lcb,
  d_FFacts5_Lcc,
  d_FFacts5_Ler1,
  d_FFacts5_Ler2,
  d_FFacts5_Ler3,
  d_FFacts6_Lz,
  d_FFacts6_Lu4,
  d_FFacts6_Lu7,
  d_FFacts6_Lu8,
  d_FFacts6_Lb1,
  d_FFacts6_Lb6,
  d_FFacts6_Ll,
  d_FFacts6_Lr,
  d_FFacts6_Lv0,
  d_FFacts6_LvS,
  d_FFacts6_Lcl⟩

/-- **HA does not prove uniform reflection for normalization.** -/
theorem HA_not_proves_RFN : ¬ ([] ⊢ₕ RFN) :=
  HA_not_proves_RFN_of (bundle_true_of fixed_lemmas)

end PC
