"""Generate PeanoPlaying/PfSubst4.lean: the commutation lemmas for substitution.

Each lemma is proved by induction on a size bound `n` of the code (as `ot_fun`
in PfFun.lean): `<name>_b` inverts the driving fact, closes the atomic cases
inline, and each compound case by a lemma `<name>_<case>`, which instantiates
the induction hypothesis at the subcodes (all binders but the last: forward
chaining finds that one) and applies the rule of `PfSub.lean` backward.
"""
H = "set_option maxHeartbeats 4000000 in\n"


def ix(binders, v):
    return len(binders) - 1 - binders.index(v)


class Ind:
    def __init__(self, name, outer, inner, hyps, concl, inv, doc):
        self.name, self.outer, self.inner, self.hyps, self.concl, self.inv, self.doc = \
            name, outer, inner, hyps, concl, inv, doc
        self.cases = []  # (inline tactic) or (lemma name, casevars, facts, aux, insts, rule)

    def ih(self):
        t = self.inner[0]
        return f"(∀ₕ {' '.join(self.inner)}, {t} <ₕ n →ₕ " + " →ₕ ".join(self.hyps) + f" →ₕ {self.concl})"

    def inline(self, tac):
        self.cases.append(("inline", tac))

    def lemma(self, suffix, casevars, facts, aux, insts, rule):
        self.cases.append(("lemma", suffix, casevars, facts, aux, insts, rule))

    def gen(self):
        out = ""
        t = self.inner[0]
        for c in self.cases:
            if c[0] != "lemma":
                continue
            _, suf, cv, facts, aux, insts, rule = c
            binders = self.outer + ["n"] + self.inner + cv
            prems = [self.ih(), f"{t} <ₕ tS n"] + facts + self.hyps
            stmt = " →ₕ\n    ".join(prems + [self.concl])
            P = len(prems)
            pre = ""
            if insts:
                pre = "  -- the induction hypothesis at the subcodes\n"
                for k, inst in enumerate(insts):
                    ws = [w if not w.startswith("S ") else f"succ (var {ix(binders, w[2:])})" for w in inst]
                    ws = [w if w.startswith("succ") else f"var {ix(binders, w)}" for w in ws]
                    pre += f"  refine Proves.cut (Proves.allE (t := {ws[0]}) (#h {P - 1 + k})) ?_; try ha_simp\n"
                    for w in ws[1:]:
                        pre += f"  refine Proves.cut (Proves.allE (t := {w}) (#h 0)) (Proves.drop2 ?_); try ha_simp\n"
            out += H + (f"theorem {self.name}_{suf} : [] ⊢ₕ (∀ₕ {' '.join(binders)},\n    {stmt}) 0 := by\n"
                        f"  s_simp; ha_intros\n{pre}  ha_split\n{aux}  ha_chain\n  s_back {rule}\n\n")
        # the induction
        ob = "".join("  apply Proves.allI; ha_simp\n" for _ in self.outer)
        bullets = ""
        for c in self.cases:
            if c[0] == "inline":
                bullets += "    · " + c[1].replace("\n", "\n      ") + "\n"
            else:
                bullets += f"    · s_back {self.name}_{c[1]}\n"
        allv = self.outer + ["n"] + self.inner
        out += H + f"""theorem {self.name}_b : [] ⊢ₕ (∀ₕ {' '.join(allv)},
    {t} <ₕ n →ₕ {" →ₕ ".join(self.hyps)} →ₕ {self.concl}) 0 := by
  s_simp
{ob}  apply Proves.ind
  · try ha_simp
    ha_intros
    refine HA.Proves.cut (HA.Proves.ofNil not_lt_zero) ?_
    try ha_simp
    ha_fwd_head
    ha_split
  · try ha_simp
    ha_intros; ha_split
    s_apply {self.inv}
    ha_split
{bullets}
"""
        # the statement without the bound
        vs = self.outer + self.inner
        m = len(self.hyps)
        args = [f"var {ix(vs, v)}" for v in self.outer] + [f"succ (var {ix(vs, t)})"] + \
               [f"var {ix(vs, v)}" for v in self.inner]
        acc = "Proves.impE (#h 1) (#h 0)"
        for i in range(m):
            acc = f"Proves.impE ({acc}) (#h {2 + (m - 1 - i)})"
        out += H + f"""/-- {self.doc} -/
theorem {self.name} : [] ⊢ₕ (∀ₕ {' '.join(vs)},
    {" →ₕ ".join(self.hyps)} →ₕ {self.concl}) 0 := by
  s_simp; ha_intros
  ha_inst {self.name}_b at [{", ".join(args)}]
  ha_inst lt_succ_self at [var {ix(vs, t)}]
  s_simp; ha_simp
  exact {acc}

"""
        return out


def ST(d, s, a, b): return f"SubTm {d} (pv {s}) (pv {a}) (pv {b})"
def SF(d, s, a, b): return f"SubFm {d} (pv {s}) (pv {a}) (pv {b})"
def RT(d, s, a, b): return f"RenTm {d} (pv {s}) (pv {a}) (pv {b})"
def RF(d, s, a, b): return f"RenFm {d} (pv {s}) (pv {a}) (pv {b})"
def OT(d, a, u, b): return f"OpenTm {d} (pv {a}) (pv {u}) (pv {b})"
def OF(d, a, u, b): return f"OpenFm {d} (pv {a}) (pv {u}) (pv {b})"


D, SD, SSD = "(pv d)", "(ps (pv d))", "(ps (ps (pv d)))"
SZ = "  s_have {sz}; ha_chain\n  s_have lt_bvd; ha_chain\n"
TCOMP = [("s", "sP", 1), ("a", "aP", 2), ("m", "mP", 2)]
FCOMP = [("and", "andP"), ("or", "orP"), ("imp", "impP")]
FBIND = [("ex", "exP"), ("all", "allP")]

# ---------------------------------------------------------------- 1. opening
L = "fIsF l (cnsP (pv u) (pn 0))"
ot = Ind("ot_st", ["d", "u", "l"], ["t", "o"],
         [f"LocClosedTm {SD} (pv t)", OT(D, "t", "u", "o"), L], ST(D, "l", "t", "o"),
         "inv_ot", "Opening at `d` by `u` is substitution at depth `d` by `[u]`.")
ot.inline("s_back st2_bvLt")
ot.inline("t_have lc_inv_bv; ha_chain\ns_have lt_succ_clash; ha_chain")
ot.inline("s_back st_bv_eq")
ot.inline("s_back st2_pv")
ot.inline("s_back st2_z")
for nm, P, k in TCOMP:
    if k == 1:
        ot.lemma(nm, ["w", "r"], [f"fIsF t ({P} (pv w))", f"fIsF o ({P} (pv r))", OT(D, "w", "u", "r")],
                 SZ.format(sz=f"sz_{nm}") + f"  t_have lc_inv_{nm}; ha_chain\n", [["w"]], f"ISU_st{nm.upper()}")
    else:
        ot.lemma(nm, ["w", "v", "r", "q"],
                 [f"fIsF t ({P} (pv w) (pv v))", f"fIsF o ({P} (pv r) (pv q))", OT(D, "w", "u", "r"), OT(D, "v", "u", "q")],
                 SZ.format(sz=f"sz_{nm}") + f"  t_have lc_inv_{nm}; ha_chain\n", [["w"], ["v"]], f"ISU_st{nm.upper()}")

of = Ind("of_sf", ["u", "l"], ["φ", "d", "o"],
         [f"LocClosedFm {SD} (pv φ)", OF(D, "φ", "u", "o"), L], SF(D, "l", "φ", "o"),
         "inv_of", "Opening at `d` by `u` is substitution at depth `d` by `[u]`.")
of.inline("t_have lcf_inv_eq; ha_chain\ns_back ISU_sfEq\nall_goals s_back ot_st")
of.inline("s_back sf2_bot")
for nm, P in FCOMP:
    of.lemma(nm, ["α", "β", "α'", "β'"],
             [f"fIsF φ ({P} (pv α) (pv β))", f"fIsF o ({P} (pv α') (pv β'))", OF(D, "α", "u", "α'"), OF(D, "β", "u", "β'")],
             SZ.format(sz=f"sz_{nm}") + f"  t_have lcf_inv_{nm}; ha_chain\n", [["α", "d"], ["β", "d"]],
             f"ISU_sf{nm.capitalize()}")
for nm, P in FBIND:
    of.lemma(nm, ["α", "α'"], [f"fIsF φ ({P} (pv α))", f"fIsF o ({P} (pv α'))", OF(SD, "α", "u", "α'")],
             SZ.format(sz=f"sz_{nm}") + f"  t_have lcf_inv_{nm}; ha_chain\n", [["α", "S d"]],
             f"ISU_sf{nm.capitalize()}")

# ---------------------------------------------------------------- 2. composition
FX = ["SLen (pv l) (pn 1)", "fIsF l (cnsP (pv u) (pn 0))", "fIsF l2 (cnsP (pv u) (pv σ))", "SClTm (pv u)", "SClList (pv σ)"]
sc = Ind("st_cons", ["d", "σ", "l", "l2", "u"], ["t", "t1", "o"],
         [ST(SD, "σ", "t", "t1"), ST(D, "l", "t1", "o")] + FX, ST(D, "l2", "t", "o"),
         "invSU_st", "Substituting `σ` at `d + 1`, then `[u]` at `d`, is substituting `u :: σ` at `d`.")
sc.inline("s_apply sts_bv; ha_split\n· s_back st2_bvLt\n· s_apply nth_single; ha_split\n  s_apply nth_z_cl; ha_split\n  s_back ISU_stBvGe")
sc.inline("s_have cl_nth; ha_chain\ns_apply st_cl_eq; ha_split\ns_apply off_shift; ha_split\ns_apply ISU_nthS; ha_split\ns_back ISU_stBvGe")
sc.inline("s_apply sts_pv; ha_split\ns_back st2_pv")
sc.inline("s_apply sts_z; ha_split\ns_back st2_z")
for nm, P, k in TCOMP:
    if k == 1:
        sc.lemma(nm, ["w", "w1"], [f"fIsF t ({P} (pv w))", f"fIsF t1 ({P} (pv w1))", ST(SD, "σ", "w", "w1")],
                 SZ.format(sz=f"sz_{nm}") + f"  s_apply sts_{nm}; ha_split\n", [["w", "w1"]], f"ISU_st{nm.upper()}")
    else:
        sc.lemma(nm, ["w", "v", "w1", "v1"],
                 [f"fIsF t ({P} (pv w) (pv v))", f"fIsF t1 ({P} (pv w1) (pv v1))", ST(SD, "σ", "w", "w1"), ST(SD, "σ", "v", "v1")],
                 SZ.format(sz=f"sz_{nm}") + f"  s_apply sts_{nm}; ha_split\n", [["w", "w1"], ["v", "v1"]], f"ISU_st{nm.upper()}")

sfc = Ind("sf_cons", ["σ", "l", "l2", "u"], ["φ", "d", "φ1", "o"],
          [SF(SD, "σ", "φ", "φ1"), SF(D, "l", "φ1", "o")] + FX, SF(D, "l2", "φ", "o"),
          "invSU_sf", "Substituting `σ` at `d + 1`, then `[u]` at `d`, is substituting `u :: σ` at `d`.")
sfc.inline("s_apply sfs_eq; ha_split\ns_back ISU_sfEq\nall_goals s_back st_cons")
sfc.inline("s_apply sfs_bot; ha_split\ns_back sf2_bot")
for nm, P in FCOMP:
    sfc.lemma(nm, ["α", "β", "α1", "β1"],
              [f"fIsF φ ({P} (pv α) (pv β))", f"fIsF φ1 ({P} (pv α1) (pv β1))", SF(SD, "σ", "α", "α1"), SF(SD, "σ", "β", "β1")],
              SZ.format(sz=f"sz_{nm}") + f"  s_apply sfs_{nm}; ha_split\n", [["α", "d", "α1"], ["β", "d", "β1"]],
              f"ISU_sf{nm.capitalize()}")
for nm, P in FBIND:
    sfc.lemma(nm, ["α", "α1"], [f"fIsF φ ({P} (pv α))", f"fIsF φ1 ({P} (pv α1))", SF(SSD, "σ", "α", "α1")],
              SZ.format(sz=f"sz_{nm}") + f"  s_apply sfs_{nm}; ha_split\n", [["α", "S d", "α1"]],
              f"ISU_sf{nm.capitalize()}")

# ---------------------------------------------------------------- 3. renaming
FR = ["SComp (pv σ) (pv ρ) (pv τ)"]
rt = Ind("rt_st", ["d", "ρ", "σ", "τ"], ["t", "t1", "o"],
         [RT(D, "ρ", "t", "t1"), ST(D, "σ", "t1", "o")] + FR, ST(D, "τ", "t", "o"),
         "invSU_rt", "Renaming by `ρ`, then substituting `σ`, is substituting `σ ∘ ρ`.")
rt.inline("s_apply sts_bv; ha_split\n· s_back st2_bvLt\n· s_have off_lt; ha_chain")
rt.inline("s_apply sts_bv; ha_split\n· s_have off_lt; ha_chain\n· s_have off_fun; ha_chain\n  s_have comp_nth; ha_chain\n  s_back ISU_stBvGe")
rt.inline("s_apply sts_pv; ha_split\ns_back st2_pv")
rt.inline("s_apply sts_z; ha_split\ns_back st2_z")
for nm, P, k in TCOMP:
    if k == 1:
        rt.lemma(nm, ["w", "w1"], [f"fIsF t ({P} (pv w))", f"fIsF t1 ({P} (pv w1))", RT(D, "ρ", "w", "w1")],
                 SZ.format(sz=f"sz_{nm}") + f"  s_apply sts_{nm}; ha_split\n", [["w", "w1"]], f"ISU_st{nm.upper()}")
    else:
        rt.lemma(nm, ["w", "v", "w1", "v1"],
                 [f"fIsF t ({P} (pv w) (pv v))", f"fIsF t1 ({P} (pv w1) (pv v1))", RT(D, "ρ", "w", "w1"), RT(D, "ρ", "v", "v1")],
                 SZ.format(sz=f"sz_{nm}") + f"  s_apply sts_{nm}; ha_split\n", [["w", "w1"], ["v", "v1"]], f"ISU_st{nm.upper()}")

rf = Ind("rf_sf", ["ρ", "σ", "τ"], ["φ", "d", "φ1", "o"],
         [RF(D, "ρ", "φ", "φ1"), SF(D, "σ", "φ1", "o")] + FR, SF(D, "τ", "φ", "o"),
         "invSU_rf", "Renaming by `ρ`, then substituting `σ`, is substituting `σ ∘ ρ`.")
rf.inline("s_apply sfs_eq; ha_split\ns_back ISU_sfEq\nall_goals s_back rt_st")
rf.inline("s_apply sfs_bot; ha_split\ns_back sf2_bot")
for nm, P in FCOMP:
    rf.lemma(nm, ["α", "β", "α1", "β1"],
             [f"fIsF φ ({P} (pv α) (pv β))", f"fIsF φ1 ({P} (pv α1) (pv β1))", RF(D, "ρ", "α", "α1"), RF(D, "ρ", "β", "β1")],
             SZ.format(sz=f"sz_{nm}") + f"  s_apply sfs_{nm}; ha_split\n", [["α", "d", "α1"], ["β", "d", "β1"]],
             f"ISU_sf{nm.capitalize()}")
for nm, P in FBIND:
    rf.lemma(nm, ["α", "α1"], [f"fIsF φ ({P} (pv α))", f"fIsF φ1 ({P} (pv α1))", RF(SD, "ρ", "α", "α1")],
             SZ.format(sz=f"sz_{nm}") + f"  s_apply sfs_{nm}; ha_split\n", [["α", "S d", "α1"]],
             f"ISU_sf{nm.capitalize()}")

HEAD = """import PeanoPlaying.PfSubst3

/-!
# Substitution of codes, inside HA: commutation

Generated by `scripts/gensubst4.py`.

* `ot_st`, `of_sf`: opening at `d` by `u` is substitution at depth `d` by `[u]`.
* `st_cons`, `sf_cons`: substituting `σ` at `d + 1`, then `[u]` at `d`, is
  substituting `u :: σ` at `d`.
* `rt_st`, `rf_sf`: renaming by `ρ`, then substituting `σ`, is substituting `σ ∘ ρ`.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)

set_option maxRecDepth 20000

"""
import re


def inv_succ(name, new):
    """The inversion `name` of PfSub.lean, at a depth `S d` (it then matches only such facts)."""
    src = open("../PeanoPlaying/PfSub.lean", encoding="utf-8").read()
    i = src.index(f"theorem {name} :")
    j = src.index(":= by", i)
    st = src[i:j].replace(f"theorem {name} :", f"theorem {new} :")
    st = st.replace("(pv x0)", "(ps (pv x0))").replace("<ₕ x0", "<ₕ tS x0")
    return H + st + """:= by
  s_simp; ha_intros; ha_split
  s_apply """ + name + """; ha_split
  all_goals ha_or

"""


PRE = """/-- Prove a disjunction: some disjunct by `ha_auto`. -/
syntax "ha_or" : tactic
macro_rules
  | `(tactic| ha_or) => `(tactic| first
      | ha_cc
      | (ha_auto; done)
      | (apply Proves.orI₁; ha_auto; done)
      | (apply Proves.orI₂; ha_or))

""" + inv_succ("invSU_st", "invSU_stS") + inv_succ("invSU_sf", "invSU_sfS")


def pinned(name, new):
    """The shape inversion `name` of PfSubst2.lean, for a list of length 1 only."""
    src = open("../PeanoPlaying/PfSubst2.lean", encoding="utf-8").read()
    i = src.index(f"theorem {name} :")
    j = src.index(":= by", i)
    st = src[i:j].replace(f"theorem {name} : [] ⊢ₕ (∀ₕ ", f"theorem {new} : [] ⊢ₕ (∀ₕ ", 1)
    k = st.index(",\n    ") + len(",\n    ")
    st = st[:k] + "SLen (pv σ) (pn 1) →ₕ " + st[k:]
    return H + st + """:= by
  s_simp; ha_intros; ha_split
  s_apply """ + name + """; ha_split
  all_goals ha_or

"""


PRE += H + """theorem nth_z_cl : [] ⊢ₕ (∀ₕ u σ c, SClList (pv σ) →ₕ fIsF c (cnsP (pv u) (pv σ)) →ₕ
    SNth (pv c) (pn 0) (pv u)) 0 := by
  s_simp; ha_intros; ha_split
  s_back ISU_nthZ

"""
PRE += "".join(pinned(f"sts_{x}", f"sts1_{x}") for x in ["bv", "pv", "z", "s", "a", "m"])
PRE += "".join(pinned(f"sfs_{x}", f"sfs1_{x}") for x in ["eq", "bot", "and", "or", "imp", "ex", "all"])
for ind in [sc, sfc]:
    ind.cases = [tuple(x.replace("sts_", "sts1_").replace("sfs_", "sfs1_") if isinstance(x, str) else x for x in c)
                 for c in ind.cases]
sc.inv = "invSU_stS"
sfc.inv = "invSU_sfS"
import sys
which = sys.argv[1:] or ["ot", "of", "sc", "sfc", "rt", "rf"]
objs = {"ot": ot, "of": of, "sc": sc, "sfc": sfc, "rt": rt, "rf": rf}
body = "".join(objs[w].gen() for w in ["ot", "of", "sc", "sfc", "rt", "rf"] if w in which)
open("../PeanoPlaying/PfSubst4.lean", "w", encoding="utf-8").write(HEAD + PRE + body + "end PC\n")
print("ok")
