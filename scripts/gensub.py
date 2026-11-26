"""Generate PeanoPlaying/PfSub.lean: simultaneous substitution and renaming of codes.

Lists are `0` (nil) and `cnsC x l` (`S⟨x, l⟩`), as contexts.
`offF d p j`  : `p = d + j`.
`nthF σ j w`  : `w` is entry `j` of `σ`.
`lenF l n`    : `l` has `n` entries.
`cpF σ ρ τ`   : `τ[j] = σ[ρ[j]]` (substituting `σ` after renaming by `ρ`).
`raF ts σ σf` : `σf = reverse ts ++ σ`.
`anF m B c`   : `c = ∀^m B`.
`stF d σ t t'`, `sfF d σ φ ψ`: below depth `d` nothing changes; `bv (d + j)`
  becomes `σ[j]` (meant for closed `σ`; a missing entry: no rule).
`rtF d ρ t t'`, `rfF d ρ φ ψ`: `bv (d + j)` becomes `bv (d + ρ[j])`.
"""
from gentable import Gen, LT


def structural(f, ft, k, sk):
    """Term and formula rules of the table `f`/`ft` (prefix `k`): all but the bound variables."""
    T, F = ft, f
    return [
        (f"{k}Pv", "d σ a", f"{T} d σ (pvC a) (pvC a)", [], []),
        (f"{k}Z", "d σ", f"{T} d σ zC zC", [], []),
        (f"{k}S", "d σ w r", f"{T} d σ (sC w) (sC r)", [f"{T} d σ w r"], []),
        (f"{k}A", "d σ w₁ w₂ r₁ r₂", f"{T} d σ (aC w₁ w₂) (aC r₁ r₂)", [f"{T} d σ w₁ r₁", f"{T} d σ w₂ r₂"], []),
        (f"{k}M", "d σ w₁ w₂ r₁ r₂", f"{T} d σ (mC w₁ w₂) (mC r₁ r₂)", [f"{T} d σ w₁ r₁", f"{T} d σ w₂ r₂"], []),
        (f"{sk}Eq", "d σ w₁ w₂ r₁ r₂", f"{F} d σ (eqC w₁ w₂) (eqC r₁ r₂)", [f"{T} d σ w₁ r₁", f"{T} d σ w₂ r₂"], []),
        (f"{sk}Bot", "d σ", f"{F} d σ botC botC", [], []),
        (f"{sk}And", "d σ φ ψ φ' ψ'", f"{F} d σ (andC φ ψ) (andC φ' ψ')", [f"{F} d σ φ φ'", f"{F} d σ ψ ψ'"], []),
        (f"{sk}Or", "d σ φ ψ φ' ψ'", f"{F} d σ (orC φ ψ) (orC φ' ψ')", [f"{F} d σ φ φ'", f"{F} d σ ψ ψ'"], []),
        (f"{sk}Imp", "d σ φ ψ φ' ψ'", f"{F} d σ (impC φ ψ) (impC φ' ψ')", [f"{F} d σ φ φ'", f"{F} d σ ψ ψ'"], []),
        (f"{sk}Ex", "d σ φ φ'", f"{F} d σ (exC φ) (exC φ')", [f"{F} (SUCC d) σ φ φ'"], []),
        (f"{sk}All", "d σ φ φ'", f"{F} d σ (allC φ) (allC φ')", [f"{F} (SUCC d) σ φ φ'"], []),
    ]


R = [
    ("offZ", "j", "offF ZERO j j", [], []),
    ("offS", "d p j", "offF (SUCC d) (SUCC p) j", ["offF d p j"], []),
    ("nthZ", "w σ", "nthF (cnsC w σ) ZERO w", [], []),
    ("nthS", "y σ j w", "nthF (cnsC y σ) (SUCC j) w", ["nthF σ j w"], []),
    ("lenZ", "", "lenF ZERO ZERO", [], []),
    ("lenS", "y l n", "lenF (cnsC y l) (SUCC n)", ["lenF l n"], []),
    ("cpZ", "σ", "cpF σ ZERO ZERO", [], []),
    ("cpS", "σ k ρ w τ", "cpF σ (cnsC k ρ) (cnsC w τ)", ["nthF σ k w", "cpF σ ρ τ"], []),
    ("raZ", "σ", "raF ZERO σ σ", [], []),
    ("raS", "u ts σ σf", "raF (cnsC u ts) σ σf", ["raF ts (cnsC u σ) σf"], []),
    ("anZ", "B", "anF ZERO B B", [], []),
    ("anS", "m B c", "anF (SUCC m) B (allC c)", ["anF m B c"], []),
    ("stBvLt", "d σ p", "stF d σ (bvC p) (bvC p)", [], [LT("p", "d")]),
    ("stBvGe", "d σ p j w", "stF d σ (bvC p) w", ["offF d p j", "nthF σ j w"], []),
] + structural("sfF", "stF", "st", "sf") + [
    ("rtBvLt", "d σ p", "rtF d σ (bvC p) (bvC p)", [], [LT("p", "d")]),
    ("rtBvGe", "d σ p j k q", "rtF d σ (bvC p) (bvC q)", ["offF d p j", "nthF σ j k", "offF d q k"], []),
] + structural("rfF", "rtF", "rt", "rf") + [
    ("clPv", "a", "ccF (pvC a)", [], []),
    ("clZ", "", "ccF zC", [], []),
    ("clS", "w", "ccF (sC w)", ["ccF w"], []),
    ("clA", "w u", "ccF (aC w u)", ["ccF w", "ccF u"], []),
    ("clM", "w u", "ccF (mC w u)", ["ccF w", "ccF u"], []),
    ("clNil", "", "cllF ZERO", [], []),
    ("clCons", "w σ", "cllF (cnsC w σ)", ["ccF w", "cllF σ"], []),
]

spec = {
    "hnames": {"offF": "SOff", "nthF": "SNth", "lenF": "SLen", "cpF": "SComp", "raF": "SRev",
               "anF": "SAllN", "ccF": "SClTm", "cllF": "SClList", "stF": "SubTm", "sfF": "SubFm", "rtF": "RenTm", "rfF": "RenFm"},
    "hdocs": {
        "offF": "`SOff d p j`: `p = d + j`.",
        "nthF": "`SNth σ j w`: `w` is entry `j` of the list `σ`.",
        "lenF": "`SLen l n`: the list `l` has `n` entries.",
        "cpF": "`SComp σ ρ τ`: `τ[j] = σ[ρ[j]]`, entry by entry of `ρ`.",
        "raF": "`SRev ts σ σf`: `σf` is `ts` reversed, then `σ`.",
        "anF": "`SAllN m B c`: `c` is `B` under `m` universal quantifiers.",
        "ccF": "`SClTm t`: `t` is a closed term code (as `ClosedTm`).",
        "cllF": "`SClList σ`: every entry of the list `σ` is a closed term code.",
        "stF": "`SubTm d σ t t'`: `t'` is `t` with `bv (d + j)` replaced by `σ[j]` (indices `< d` kept).",
        "sfF": "`SubFm d σ φ ψ`: `ψ` is `φ` with `bv (d + j)` replaced by `σ[j]`, counting binders.",
        "rtF": "`RenTm d ρ t t'`: `t'` is `t` with `bv (d + j)` renamed to `bv (d + ρ[j])`.",
        "rfF": "`RenFm d ρ φ ψ`: `ψ` is `φ` with `bv (d + j)` renamed to `bv (d + ρ[j])`, counting binders.",
    },
    "prefix": "su", "Prefix": "SU",
    "codes": ["bvC", "pvC", "zC", "sC", "aC", "mC", "eqC", "botC", "andC", "orC", "impC", "exC", "allC", "cnsC"],
    "facts": {"offF": ("d p j", 0), "nthF": ("σ j w", 1), "lenF": ("l n", 2), "cpF": ("σ ρ τ", 3),
              "raF": ("ts σ σf", 4), "anF": ("m B c", 5), "stF": ("d σ t u", 6), "sfF": ("d σ φ ψ", 7),
              "rtF": ("d σ t u", 8), "rfF": ("d σ φ ψ", 9), "ccF": ("t", 10), "cllF": ("σ", 11)},
    "rules": R,
    "invert": ["offF", "nthF", "lenF", "cpF", "raF", "anF", "stF", "sfF", "rtF", "rfF", "ccF", "cllF"],
}

HEAD = '''import PeanoPlaying.PfIntro

/-!
# Simultaneous substitution and renaming of codes

Generated by `scripts/gensub.py`. `SubTm d σ t t'`, `SubFm d σ φ ψ`: below
depth `d` nothing changes, `bv (d + j)` becomes the closed term `σ[j]`.
`RenTm d ρ t t'`, `RenFm d ρ φ ψ`: `bv (d + j)` becomes `bv (d + ρ[j])`. Lists
are `0` and `S⟨x, l⟩`, with `SOff`, `SNth`, `SLen`, `SComp`, `SRev`, `SAllN`;
`SClTm`, `SClList`: closed terms, lists of closed terms.
-/

namespace PC
open HA Rz Rz.DSL D PT

'''

g = Gen(spec)
from notate import notate
open("../PeanoPlaying/PfSub.lean", "w", encoding="utf-8").write(notate(HEAD + g.gen() + "\nend PC\n"))
print("ok")
