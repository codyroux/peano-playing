# peano-playing

Incompleteness theorems for Heyting Arithmetic (HA), via normalization of Gödel's System T,
formalized in Lean 4 with no dependency on Mathlib.

## Main results

All results are proved, with no `sorry`. They depend only on Lean's standard axioms
(`propext`, `Quot.sound`, and `Classical.choice` for the meta-level reasoning).

**First theorem: HA does not prove that System T normalizes**
([NoNorm.lean](PeanoPlaying/NoNorm.lean))

```lean
theorem HA_not_proves_normalization : ¬ HA.Proves [] NormStmt
```

`NormStmt` is `∀c. ∃n. Typed(c) ⊃ Norm(c, n)`: every code of a closed term of type `nat`
weak-head normalizes to a numeral. It is true (`Faithful.lean`). If HA proved it, realizability
would extract a System T term computing the value of a term from its code: a self-evaluator,
which a diagonal argument rules out.

**Second theorem: HA does not prove its own uniform Σ₁ reflection**
([PfReflection.lean](PeanoPlaying/PfReflection.lean))

```lean
theorem HA_not_proves_S1_reflection :
    ¬ (∀ φ : HA.Formula, S1 φ → fmBnd 1 φ = true → HA.Proves [] (RFNof φ))

theorem HA_not_proves_RFNof_norm : ¬ HA.Proves [] (RFNof objNormEx)
```

`RFNof φ` is uniform reflection for a formula `φ(x)`: `∀x. Pr(⌜φ(ẋ)⌝) ⊃ φ(x)`, with `Pr` HA's
own provability predicate. Already the instance for the Σ₁ formula `∃n. Norm(x, n)` is not
provable. `sat_RFNof` checks that `RFNof φ` means exactly this. The same result for a
normalization-specific statement of reflection is `HA_not_proves_RFN` in
[PfMain.lean](PeanoPlaying/PfMain.lean), with `codeNormAt_spec` ([PfMeaning.lean](PeanoPlaying/PfMeaning.lean))
checking that its coding of `⌜∃n. Norm(ẋ, n)⌝` is correct.

The proof follows Gödel's second theorem in spirit. HA proves a formalized **Tait argument**:
for every typed term `c`, HA proves that there is a coded HA proof of "`c` normalizes". Combined
with reflection, this would give an HA proof of `NormStmt`, contradicting the first theorem.

Only the instance of the schema is formalized, not a single "Σ₁-soundness" sentence with a
partial truth predicate. Also, `Pr` is shown complete for HA proofs (`pr_complete`) but its
converse is not formalized. Since a stronger `Pr` would only make reflection harder to refute,
the converse isn't needed for the result.

## Overview of the development

The objects:

* **System T** ([Basic.lean](PeanoPlaying/Basic.lean)): Church-style terms (`var`, `app`, `lam`,
  `zero`, `succ`, `rect`, `pair`, `fst`, `snd`), typing, weak-head reduction, and Cantor codes
  `code : Term → Nat`.
* **HA** ([HA.lean](PeanoPlaying/HA.lean)): terms and formulas with de Bruijn variables,
  natural-deduction proofs `HA.Proves Γ φ`, and truth `sat e φ` in the standard model
  ([Arith.lean](PeanoPlaying/Arith.lean)).

### First theorem

| Files | Content |
|---|---|
| `Prelim`, `Judgment`, `JSoundness`, `Truth` | an inductive realizability judgment for HA with System T realizers, and its soundness |
| `Encode`, `EncodeSound`, `EncodeComplete`, `Faithful` | `Typed(c)` and `Norm(c, n)` as HA formulas, through *derivation tables*, which are β-coded lists of facts in which each entry follows from earlier ones by a rule formula; faithfulness of the encoding |
| `NoNorm` | the theorem |

### Second theorem

The second theorem is the bulk of the development (`Pf*` files). Everything happens inside HA,
so every argument about codes must be an actual HA derivation. The main stages:

1. **Coded HA proofs** (`PfSyntax`, `PfRules`, `PfIntro`, `Sigma1`): a locally-nameless coding
   of HA formulas, the provability predicate `Pr` as a derivation table (`JustPf`), Σ₁-completeness
   `s1_complete`, and the first derivability condition.
2. **HA proof automation** (`HAKit`, `HACC`, `HABack`, `HAOrder`, `HAPair`, `HADiv`, `HACRT`,
   `HAMono`, `HATable`): tactics such as `ha_simp` (substitution), `ha_cc` (congruence closure
   with pair injectivity) and `ha_ring`, and reasoning about Cantor pairs and β-codes inside HA.
3. **Typing is decidable in HA** (`HATyped`, `HATypedDec`, `TypedDec`):
   `HA ⊢ ∀c. Typed(c) ∨ ¬Typed(c)`.
4. **Formalized Tait** (`PfTait` and the files it imports):
   * reducibility predicates `Red_A` as codes (`PfRC`);
   * closure under weak-head expansion (`PfRx*`);
   * substitution and renaming of codes (`PfSub*`, `PfFun`, `PfGeneric`);
   * the fundamental lemma, one case per typing rule (`PfFund*`, `PfRect*`, `PfFundAll`);
   * closedness of typed terms and `tait_core` (`PfShift`).
5. **The bundle** (`PfObj`, `PfHorn`, `PfHornTrue`, `PfTabA`, `PfBundleBase`, `PfBundle`, `PfS1`):
   the internal proofs need fixed codes (of `∃n. Norm(x, n)`, application, projections,
   closedness, substitution, weak-head reduction) and 80 fixed object-level lemmas about them.
   These codes are far too large to write as numerals. Instead they are described by a single
   true **Σ₁ sentence** (`Bundle`), which HA proves by Σ₁-completeness. Its truth reduces to the
   80 HA proofs of the fixed lemmas (`FixedLemmas`, `bundle_true_of`).
6. **The fixed lemmas** (`PfD0`–`PfD8`, `PfWB`, `PfDerInd`, `PfInvSb`, `PfFunSb`, `PfClosed`,
   `PfSbEx`, `PfSbQ`): HA proofs about shifting, substitution and reduction of codes. These
   include functionality, inversion, "closed terms are unchanged by substitution" and the
   substitution lemma, mostly by induction over derivations (`HA.der_ind`).
7. **Assembly** (`PfMain`, `PfMeaning`, `PfReflection`).

Two techniques recur throughout:

* **Kernel safety.** Concrete codes are huge Cantor pairs. A definitional-equality check that
  compares a concrete code with a different-looking term makes the kernel evaluate the pairing
  function, and Lean runs out of memory. Codes are therefore always handled symbolically:
  abstract environments, statements over abstract codes such as `cna_iff`, and one-rule tables
  such as `FixK` that name a code without unfolding it.
* **Generated proofs.** Many files are generated by the Python scripts in
  [scripts/](scripts/README.md). Some of them decode Lean traces with a small congruence
  closure (`gensbq.py`, `declsl.py`).

## Building

```sh
lake build PeanoPlaying
```

This uses Lean 4 (`stable` toolchain; developed with v4.36.0) and no external dependencies.

A full build takes a few hours, and several files take 5–25 minutes each (`PfD6`, `PfD7`,
`PfD8`, the `PfFund*`/`PfRect*` files). Some files need several GB of memory.
**Build one heavy module at a time**: running two heavy Lean processes at once (for example the
editor's Lean server on a heavy file next to `lake build`) has exhausted memory. To check a
single file with a memory cap:

```sh
lake env lean -M 6000 -j 1 PeanoPlaying/PfD8.lean
```

Editing any file rebuilds everything that imports it, so avoid touching early files such as
`PfTait.lean` or `PfBundle.lean` unless necessary.
