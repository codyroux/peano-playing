"""Generate PeanoPlaying/PfBundle.lean: the truth of the bundle (stage E), from the
HA proofs of its fixed lemmas (collected as hypotheses in `FixedLemmas`).

For each component `C` (`TFacts`, `FFacts`, …, `FFacts6`):
* the witnesses and their values (codes of object formulas, numerals, lemma codes);
* `F_C_L`: the HA statement of each fixed lemma `L`;
* `C_at_i`: each Horn occurrence as the canonical one under a renaming;
* `C_c_i`: each conjunct, over an ABSTRACT environment `E` with hypotheses
  `E pos = value` (see the kernel pitfall in `PfBundleBase.lean`);
* `C_env`: reading the environment after the witnesses (generic values);
* `C_true`.
Then `bundle_true_of : FixedLemmas → sat (fun _ => 0) Bundle`.
"""
import re
from genhorntrue import SPECS

SPEC = {s[0]: s for s in SPECS}

COMPONENTS = [("TFacts", "PfRx3"), ("FFacts", "PfFund3"), ("FFacts2", "PfFund4"), ("FFacts3", "PfFund6"),
              ("FFacts4", "PfFund7"), ("FFacts5", "PfRect5"), ("FFacts6", "PfShift")]
OUTER = "K n ap fs sn cl sb wh".split()
# value: ("code", formula, arity) | ("num", k) | ("pack",)
OUTER_VAL = {"K": ("pack",), "n": ("code", "objNormEx", 1), "ap": ("code", "objApp", 3),
             "fs": ("code", "objFst", 2), "sn": ("code", "objSnd", 2), "cl": ("code", "objClosed", 1),
             "sb": ("code", "objSb", 3), "wh": ("code", "objWh", 2)}
FREE = {"num": ("objNum", 2), "rc": ("objRect", 4), "zr": ("objZr", 1), "sc": ("objSc", 2), "wb": ("objWB", 3),
        "Rp": ("objPair", 3), "Lm": ("objLam", 3), "sb1": ("objSb1", 3), "sh": ("objSh", 2),
        "PN1": ("objPN1", 2), "PN2": ("objPN2", 3)}
# raw-insertion lemma codes: name -> (formula, depth); names with depth 0 are lemmas (need a proof)
SPECIAL = {
    "TFacts": {"Ln": (".all (.imp (.ex (.and objWh objNormEx)) objNormEx)", 0),
               "La": (".all (.all (.ex objApp))", 0), "La1": (".all (.ex objApp)", 1), "La2": (".ex objApp", 2),
               "Lf": (".all (.ex objFst)", 0), "Lf1": (".ex objFst", 1),
               "Ls": (".all (.ex objSnd)", 0), "Ls1": (".ex objSnd", 1)},
}
BND = {"objNormEx": "objNormEx_bnd", "objApp": "objApp_bnd", "objFst": "objFst_bnd", "objSnd": "objSnd_bnd",
       "objClosed": "objClosed_bnd", "objSb": "objSb_bnd", "objWh": "objWh_bnd", "objNum": "objNum_bnd",
       "objRect": "objRect_bnd", "objZr": "objZr_bnd", "objSc": "objSc_bnd", "objWB": "objWB_bnd",
       "objPair": "objPair_bnd", "objLam": "objLam_bnd", "objSb1": "objSb1_bnd", "objSh": "objSh_bnd",
       "objPN1": "objPN1_bnd", "objPN2": "objPN2_bnd", "objPairAt3": "objPairAt3_bnd", "objEqAt": "objEqAt_bnd",
       "objSuccAt": "objSuccAt_bnd", "objZeroAt": "objZeroAt_bnd"}


def bnd(f):
    m = re.fullmatch(r"\(objPairAt (\d+)\)", f)
    if m:
        return f"(objPairAt_bnd {m.group(1)})"
    m = re.fullmatch(r"\(objPairAt0 (\d+) (\d+)\)", f)
    if m:
        return f"(objPairAt0_bnd {m.group(1)} {m.group(2)})"
    return BND[f]


def split_top(s, sep):
    out, depth, cur, i = [], 0, "", 0
    while i < len(s):
        if s.startswith(sep, i) and depth == 0:
            out.append(cur.strip()); cur = ""; i += len(sep); continue
        c = s[i]
        depth += c == "("
        depth -= c == ")"
        cur += c
        i += 1
    out.append(cur.strip())
    return out


def args_of(s):
    """Top-level arguments of an application `head a1 a2 …`."""
    toks = split_top(s, " ")
    return toks[0], [t for t in toks[1:] if t]


def strip_pv(a):
    m = re.fullmatch(r"\(pv (\w+)\)", a)
    return m.group(1) if m else a


def parse(comp, fname):
    src = open(f"../PeanoPlaying/{fname}.lean", encoding="utf-8").read()
    i = src.index(f"def {comp} (K n ap fs sn cl sb wh : T) : F :=")
    body = src[i:].split("\n\n")[0]
    body = body.split(":=", 1)[1]
    head, rest = body.split(",", 1)
    names = head.replace("∃ₕ", "").split()
    conjs = [" ".join(c.split()) for c in split_top(rest, "∧ₕ")]
    return names, conjs


def lst(g):
    return "[" + ", ".join(map(str, g)) + "]"


def formula_of(v):
    return v[1]


def fm_text(spec, argf):
    name, params, k, leaves, cleaves = spec
    pr = lambda P, g: f"({argf[P]}, {lst(g)})"
    if cleaves is None:
        p = len(leaves) - 1
        return f"hornFm {k} [{', '.join(pr(P, g) for P, g in leaves[:p])}] {pr(*leaves[p])}"
    return f"exHornFm {k} [{', '.join(pr(P, g) for P, g in leaves)}] [{', '.join(pr(P, g) for P, g in cleaves)}]"


def value_text(v):
    if v[0] == "code":
        return f"cd {v[2]} {v[1]}"
    if v[0] == "num":
        return f"numCd {v[1]}"
    return "ptVal kPT"


OUT = []
LEMMAS = []        # (hyp name, formula def name)


def gen_component(comp, fname):
    names, conjs = parse(comp, fname)
    N = len(names)
    D = 8 + N
    lvl = {x: i for i, x in enumerate(OUTER)}
    lvl.update({x: 8 + j for j, x in enumerate(names)})
    pos = {x: D - 1 - lvl[x] for x in lvl}
    val = dict(OUTER_VAL)
    defs = []
    for x, (f, d) in SPECIAL.get(comp, {}).items():
        if d == 0:
            dn = f"F_{comp}_{x}"
            defs.append(f"def {dn} : HA.Formula := {f}")
            val[x] = ("code", dn, 0)
            LEMMAS.append((f"p_{comp}_{x}", dn))
        else:
            val[x] = ("code", f"({f})", d)
    for x in names:
        if x in FREE:
            val[x] = ("code",) + FREE[x]
    # pass 1: atoms and numerals
    for c in conjs:
        h, a = args_of(c)
        if h == "NumCode":
            val[strip_pv(a[1])] = ("num", int(re.fullmatch(r"\(pn (\d+)\)", a[0]).group(1)))
    for c in conjs:
        h, a = args_of(c)
        if h == "PairAtF":
            val[a[0]] = ("code", f"(objPairAt {val[a[1]][1]})", 2)
        elif h == "PairAt0F":
            val[a[0]] = ("code", f"(objPairAt0 {val[a[1]][1]} {val[a[2]][1]})", 1)
        elif h == "PairAt3F":
            val[a[0]] = ("code", "objPairAt3", 3)
        elif h == "EqAtF":
            val[a[0]] = ("code", "objEqAt", 2)
        elif h == "SuccAtF":
            val[a[0]] = ("code", "objSuccAt", 2)
        elif h == "ZeroAtF":
            val[a[0]] = ("code", "objZeroAt", 1)
    # pass 2: Horn lemma codes
    horn = {}
    for i, c in enumerate(conjs):
        h, a = args_of(c)
        if h in SPEC:
            spec = SPEC[h]
            ps = [strip_pv(x) for x in a]
            assert len(ps) == len(spec[1]) + 1, (comp, c)
            argf = {P: formula_of(val[x]) for P, x in zip(spec[1], ps[:-1])}
            for P, x in zip(spec[1], ps[:-1]):
                assert val[x][0] == "code", (comp, c, x)
            L = ps[-1]
            dn = f"F_{comp}_{L}"
            defs.append(f"def {dn} : HA.Formula := {fm_text(spec, argf)}")
            val[L] = ("code", dn, 0)
            LEMMAS.append((f"p_{comp}_{L}", dn))
            horn[i] = (h, ps, argf)
    for x in names:
        assert x in val, (comp, x)
    OUT.append(f"/-! ## `{comp}` ({N} witnesses, depth {D}) -/\n")
    OUT.extend(d + "\n" for d in defs)
    OUT.append("")

    def subst_names(c):
        return re.sub(r"\b(" + "|".join(sorted(lvl, key=len, reverse=True)) + r")\b",
                      lambda m: f"(lv {lvl[m.group(1)]})", c)

    def mentioned(c):
        seen = []
        for m in re.finditer(r"\b(\w+)\b", c):
            if m.group(1) in lvl and m.group(1) not in seen:
                seen.append(m.group(1))
        return seen

    clemmas = []
    for i, c in enumerate(conjs):
        h, a = args_of(c)
        ms = mentioned(c)
        hyps = " ".join(f"(h{pos[x]} : E {pos[x]} = {value_text(val[x])})" for x in ms)
        stmt = f"sat E ({subst_names(c)} {D})"
        extra = ""
        rw = ", ".join(f"h{pos[x]}" for x in ms)
        if i in horn:
            h, ps, argf = horn[i]
            spec = SPEC[h]
            n = len(spec[1])
            sig = list(reversed(ps))          # var 0 = L, var n = first param
            sc = "Tm.var"
            for x in reversed(sig):
                sc = f"(Tm.scons (.var {pos[x]}) {sc})"
            canon = " ".join(f"(pv (lv {j}))" for j in range(n + 1))
            OUT.append(f"set_option maxHeartbeats 4000000 in\ntheorem {comp}_at{i} : {subst_names(c)} {D} =\n"
                       f"    ({h} {canon} {n + 1}).subst\n      {sc} := by\n  simp only [{h}]; s_simp; ha_simp\n")
            L = ps[-1]
            pn = f"p_{comp}_{L}"
            extra = f" ({pn} : [] ⊢ₕ F_{comp}_{L})"
            fs = " ".join(f"({argf[P]})" if not argf[P].startswith("(") else argf[P] for P in spec[1])
            bs = " ".join(bnd(argf[P]) for P in spec[1])
            es = " ".join(f"(by sc_simp; exact h{pos[x]})" for x in ps)
            proof = (f"  refine sat_of_subst _ {comp}_at{i} ?_\n"
                     f"  exact {h}_true {fs} {bs} {pn} _\n    {es}")
        elif h in ("PairAtF", "PairAt0F", "PairAt3F", "EqAtF", "SuccAtF", "ZeroAtF", "KIs", "fIsF"):
            unf = [value_text(val[x]).split()[-1] for x in ms if value_text(val[x]).split()[-1].startswith("F_")]
            proof = f"  shape_simp\n  simp only [{rw}]\n"
            if h == "KIs":
                proof += "  simp only [ptVal_kPT, kC, codeOf, sp]\n"
            if unf:
                proof += f"  simp only [{', '.join(unf)}]\n"
            proof += "  shape_close"
        elif h == "NumCode":
            t = strip_pv(a[1])
            proof = f"  shape_simp; rw [h{pos[t]}]; exact nc_sem (fun _ => 0) {val[t][1]}"
        elif h == "LocClosedFm":
            x = strip_pv(a[1])
            dd = int(re.fullmatch(r"\(pn (\d+)\)", a[0]).group(1))
            assert dd == val[x][2], (comp, c)
            proof = (f"  simp only [LocClosedFm, fDerLC, lcfP, buildF, sat_der _ _ sat_JustLC]; fact_simp\n"
                     f"  rw [h{pos[x]}]; exact lcf_encF_d _ {dd} {val[x][1]}")
        elif h == "Deriv":
            x = strip_pv(a[1])
            pn = f"p_{comp}_{x}"
            extra = f" ({pn} : [] ⊢ₕ {val[x][1]})"
            proof = (f"  simp only [Deriv, fDerP, pfP, buildF, sat_der _ _ sat_JustPf]; fact_simp\n"
                     f"  rw [h{pos[x]}]; exact pr_complete {pn}")
        elif h == "KLC":
            xs = [strip_pv(y) for y in a]
            ars = [val[x][2] for x in xs]
            parts = []
            for x, dd in zip(xs, ars):
                parts.append(f"  · simp only [LocClosedFm, fDerLC, lcfP, buildF, sat_der _ _ sat_JustLC]; fact_simp\n"
                             f"    rw [h{pos[x]}]; exact lcf_encF_d _ {dd} {val[x][1]}")
            proof = ("  simp only [KLC, fAnds, fAnd, sat_and]\n  refine ⟨" + ", ".join(["?_"] * len(xs)) + "⟩\n"
                     + "\n".join(parts))
        else:
            raise Exception((comp, c))
        OUT.append(f"set_option maxHeartbeats 4000000 in\ntheorem {comp}_c{i} (E : Nat → Nat) {hyps}{extra} :\n"
                   f"    {stmt} := by\n{proof}\n")
        clemmas.append((i, ms, extra))
    # environment reading
    av = [f"a{j}" for j in range(N)]
    E = "e"
    for x in av[::-1]:
        E = f"scons {x} ({E})"
    E = E.replace("(e)", "e")
    reads = [f"E {j} = a{j}" for j in range(N)] + [f"E {N + m} = e {m}" for m in range(8)]
    OUT.append(f"theorem {comp}_env ({' '.join(av)} : Nat) (e : Nat → Nat) :\n    let E := {E}\n    "
               + " ∧ ".join(reads) + " :=\n  ⟨" + ", ".join(["rfl"] * len(reads)) + "⟩\n")
    # the component
    ohyps = " ".join(f"(o{7 - i} : e {7 - i} = {value_text(OUTER_VAL[x])})" for i, x in enumerate(OUTER))
    lh = sorted({ex for _, _, ex in clemmas if ex})
    lh = [l for l in dict.fromkeys(ex.strip() for _, _, ex in clemmas if ex)]
    wit = ", ".join(value_text(val[x]) for x in names)
    rv = " ".join(f"({value_text(val[x])})" for x in names)
    hn = [f"r{j}" for j in range(N + 8)]
    parts = []
    for i, ms, ex in clemmas:
        args = []
        for x in ms:
            p = pos[x]
            if x in OUTER:
                m = p - N
                args.append(f"(r{p}.trans o{m})")
            else:
                args.append(f"r{p}")
        if ex:
            args.append(ex.strip()[1:].split(" :")[0])
        parts.append(f"{comp}_c{i} _ " + " ".join(args))
    OUT.append(f"set_option maxHeartbeats 40000000 in\ntheorem {comp}_true (e : Nat → Nat) {ohyps}\n    "
               + " ".join(lh) + f" :\n    sat e ({comp} (lv 0) (lv 1) (lv 2) (lv 3) (lv 4) (lv 5) (lv 6) (lv 7) 8) := by\n"
               f"  simp only [{comp}, fEx, fAnd, sat_ex, sat_and]\n  refine ⟨{wit}, ?_⟩\n"
               f"  obtain ⟨{', '.join(hn)}⟩ := {comp}_env {' '.join(f'({value_text(val[x])})' for x in reversed(names))} e\n"
               f"  exact ⟨{', '.join(parts)}⟩\n")
    return lh


comp_hyps = {}
for comp, fname in COMPONENTS:
    comp_hyps[comp] = gen_component(comp, fname)

# the bundle
fl = " ∧\n    ".join(f"([] ⊢ₕ {dn})" for _, dn in LEMMAS)
names = [hn for hn, _ in LEMMAS]
ov = [value_text(OUTER_VAL[x]) for x in OUTER]
obtain = "⟨" + ", ".join(names) + "⟩"
calls = []
for comp, _ in COMPONENTS:
    hs = [h.split(" :")[0][1:] for h in comp_hyps[comp]]
    calls.append(f"{comp}_true _ o7 o6 o5 o4 o3 o2 o1 o0 " + " ".join(hs))
envr = ", ".join(f"o{j}" for j in range(8))
E = "fun _ => 0"
OUT.append(f"/-! ## The bundle -/\n\n/-- The HA proofs of all {len(LEMMAS)} fixed lemmas (stage D). -/\n"
           f"def FixedLemmas : Prop :=\n    {fl}\n")
OUT.append(f"theorem bundle_env (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :\n    let E := scons a7 (scons a6 (scons a5 (scons a4 "
           f"(scons a3 (scons a2 (scons a1 (scons a0 (fun _ => 0))))))))\n    "
           + " ∧ ".join(f"E {j} = a{7 - j}" for j in range(8)) + " :=\n  ⟨" + ", ".join(["rfl"] * 8) + "⟩\n")
OUT.append(f"set_option maxHeartbeats 40000000 in\n/-- **The bundle is true**, given the HA proofs of the fixed lemmas. -/\n"
           f"theorem bundle_true_of (hL : FixedLemmas) : sat (fun _ => 0) Bundle := by\n"
           f"  obtain {obtain} := hL\n"
           f"  simp only [Bundle, fEx, fAnd, sat_ex, sat_and]\n"
           f"  refine ⟨{', '.join(ov)}, ?_⟩\n"
           f"  obtain ⟨{envr}⟩ := bundle_env {' '.join('(' + v + ')' for v in ov)}\n"
           f"  exact ⟨fixK_true _ (lv 0) 8 o7, {', '.join(calls)}⟩\n")

head = ('import PeanoPlaying.PfBundleBase\n\n/-!\n# The bundle is true (given the fixed lemmas)\n\n'
        'Generated by `scripts/genbundle.py`; see `PfBundleBase.lean` for the method.\n'
        f'`bundle_true_of : FixedLemmas → sat (fun _ => 0) Bundle`, with `FixedLemmas` the\n'
        f'HA proofs of the {len(LEMMAS)} fixed lemmas `F_C_L` (stage D).\n-/\n\n'
        'namespace PC\nopen HA Rz Rz.DSL D PT\n\nset_option maxRecDepth 100000\n\n')
open("../PeanoPlaying/PfBundle.lean", "w", encoding="utf-8").write(head + "\n".join(OUT) + "\nend PC\n")
print(len(LEMMAS), "lemmas")
