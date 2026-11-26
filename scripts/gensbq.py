"""Generate PeanoPlaying/PfSbQ.lean: the inputs and outputs of shift and
substitution facts are terms, in the sense that substitution of a closed term
into them has a result (`Q(t) := ∀k u. Closed u ⊃ ∃y. Sb(k, t, u, y)`).

Three inductions over derivations (as `sbEx` in PfSbEx):
  sbShOut : sh(c, d, t, r)  ⊃ Q(r)
  sbSbIn  : sb(k, t, u, r)  ⊃ Q(t)
  sbSbOut : sb(k, t, u, r)  ⊃ Q(r)     (the variable case uses sbShOut)

Two phases: `python gensbq.py trace` writes the file with `trace_state` in all
cases; run Lean on it, saving the output to `sbq_trace.txt`; then
`python gensbq.py` decodes the cases (a small congruence closure over the pair
atoms of the context) and writes the proofs.
"""
import re
import sys

OUT = "../PeanoPlaying/PfSbQ.lean"
TRACE = "sbq_trace.txt"

Q = ("∀ₕ k u q3 q2 q1 z, fPF u u q3 →ₕ fPF (tN 1) q3 q2 →ₕ fPF (tN 0) q2 q1 →ₕ "
     "fPF (tN 0) q1 z →ₕ fDerRd z →ₕ ∃ₕ y, SbD (pv k) (pv {C}) (pv u) (pv y)")
SH_CHAIN = ("∀ₕ c0 d0 t0 r0 p3 p2 p1, fPF t0 r0 p3 →ₕ fPF d0 p3 p2 →ₕ fPF c0 p2 p1 →ₕ "
            "fPF (tN 0) p1 (lv 0) →ₕ ")
SB_CHAIN = ("∀ₕ k0 t0 u0 r0 p3 p2 p1, fPF u0 r0 p3 →ₕ fPF t0 p3 p2 →ₕ fPF k0 p2 p1 →ₕ "
            "fPF (tN 1) p1 (lv 0) →ₕ ")

# name, chain, component (binder), component position in [A1, A2, A3, A4], doc
PROPS = [
    ("sbShOut", SH_CHAIN, "r0", 3, "The output of a shift fact is a term."),
    ("sbSbIn", SB_CHAIN, "t0", 1, "The input of a substitution fact is a term."),
    ("sbSbOut", SB_CHAIN, "r0", 3, "The output of a substitution fact is a term."),
]


# ---------------------------------------------------------------- parsing
def tokenize(s):
    return re.findall(r"\(|\)|\.succ|\.add|var|zero|\d+", s)


def parse_term(s):
    toks = tokenize(s)
    pos = 0

    def atom():
        nonlocal pos
        t = toks[pos]
        if t == "(":
            pos += 1
            e = term()
            assert toks[pos] == ")", s
            pos += 1
            return e
        if t == "var":
            pos += 2
            return ("var", int(toks[pos - 1]))
        if t == "zero":
            pos += 1
            return ("zero",)
        raise ValueError(s)

    def term():
        nonlocal pos
        e = atom()
        while pos < len(toks) and toks[pos] in (".succ", ".add"):
            if toks[pos] == ".succ":
                pos += 1
                e = ("succ", e)
            else:
                pos += 1
                e = ("add", e, atom())
        return e

    e = term()
    assert pos == len(toks), s
    return e


def lean(e):
    if e[0] == "var":
        return f"var {e[1]}"
    if e[0] == "zero":
        return "zero"
    if e[0] == "succ":
        return f"succ ({lean(e[1])})"
    return f"add ({lean(e[1])}) ({lean(e[2])})"


def lower(e, d):
    if e[0] == "var":
        assert e[1] >= d
        return ("var", e[1] - d)
    if e[0] == "zero":
        return e
    return (e[0],) + tuple(lower(x, d) for x in e[1:])


def numeral(e):
    k = 0
    while e[0] == "succ":
        e, k = e[1], k + 1
    return k if e[0] == "zero" else None


def split_top(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def split_args(s):
    """Split `A B C` (terms, parenthesized or `zero...`) at depth 0."""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == " " and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


class Ctx:
    def __init__(self, atoms):
        self.pairs = []   # (a, b, c) as terms
        self.eqs = []
        self.prem = []    # premise derivation variables
        for a in atoms:
            if a.startswith("Formula.pair "):
                xs = split_args(a[len("Formula.pair "):])
                assert len(xs) == 3, a
                self.pairs.append(tuple(parse_term(x) for x in xs))
            elif a.startswith("Formula.fe "):
                xs = split_args(a[len("Formula.fe "):])
                self.prem.append(parse_term(xs[3]))
            elif "≐" in a and not a.startswith("∀") and not a.startswith("∃") and "⋎" not in a:
                l, r = a.split("≐")
                self.eqs.append((parse_term(l.strip()), parse_term(r.strip())))
        self.uf = {}
        for (a, b, c) in self.pairs:
            for x in (a, b, c):
                self.find(lean(x))
        self.numerals = {}
        for (l, r) in self.eqs:
            self.union(lean(l), lean(r))
            for x in (l, r):
                if numeral(x) is not None:
                    self.numerals[lean(x)] = numeral(x)
        changed = True
        while changed:
            changed = False
            ps = self.pairs
            for i in range(len(ps)):
                for j in range(i + 1, len(ps)):
                    a1, b1, c1 = map(lean, ps[i])
                    a2, b2, c2 = map(lean, ps[j])
                    if self.same(c1, c2):
                        if not (self.same(a1, a2) and self.same(b1, b2)):
                            self.union(a1, a2)
                            self.union(b1, b2)
                            changed = True
                    elif self.same(a1, a2) and self.same(b1, b2):
                        self.union(c1, c2)
                        changed = True

    def find(self, x):
        self.uf.setdefault(x, x)
        while self.uf[x] != x:
            self.uf[x] = self.uf[self.uf[x]]
            x = self.uf[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.uf[a] = b

    def same(self, a, b):
        return self.find(a) == self.find(b)

    def numval(self, a):
        """The numeral value of `a`, modulo the equalities."""
        g = numeral(a)
        if g is not None:
            return g
        for x in list(self.uf):
            if self.same(x, lean(a)):
                v = self.numerals.get(x)
                if v is not None:
                    return v
        return None

    def struct(self, t):
        """A pair `(tag, X, t')` with `t' ~ t`."""
        for (a, b, c) in self.pairs:
            g = self.numval(a)
            if g is not None and self.same(lean(c), t):
                return g, b
        return None

    def third(self, c, tag=None):
        """A pair `(A, B, c')` with `c' ~ c` (and `A` a numeral `tag`)."""
        for (a, b, cc) in self.pairs:
            if self.same(lean(cc), c) and (tag is None or numeral(a) == tag):
                return a, b, cc
        raise KeyError(c)

    def lit_third(self, c):
        for (a, b, cc) in self.pairs:
            if lean(cc) == c:
                return a, b
        raise KeyError(c)

    def chain(self, p):
        """`[A1, A2, A3, A4, p3, p2, p1]` of the fact `p`, and its tag."""
        tag, p1 = None, None
        for (a, b, c) in self.pairs:
            if lean(c) == p and numeral(a) is not None:
                tag, p1 = numeral(a), b
        a1, p2 = self.lit_third(lean(p1))
        a2, p3 = self.lit_third(lean(p2))
        a3, a4 = self.lit_third(lean(p3))
        return [lean(x) for x in (a1, a2, a3, a4, p3, p2, p1)], tag

    def closed_block(self, u):
        for (a, b, c) in self.pairs:
            if lean(a) == u and lean(b) == u:
                q3 = lean(c)
                _, _, q2 = next((x, y, z) for (x, y, z) in self.pairs if lean(y) == q3 and numeral(x) == 1)
                q2 = lean(q2)
                _, _, q1 = next((x, y, z) for (x, y, z) in self.pairs if lean(y) == q2 and numeral(x) == 0)
                q1 = lean(q1)
                _, _, z = next((x, y, zz) for (x, y, zz) in self.pairs if lean(y) == q1 and numeral(x) == 0)
                return [q3, q2, q1, lean(z)]
        raise KeyError(u)


GOAL_RE = re.compile(r"∃'∃'\(Formula\.pair (.+?) \(var 1\) \(var 0\) ⋏ ∃'\(Formula\.pair (.+?) \(var 1\) "
                     r"\(var 0\) ⋏ ∃'\(Formula\.pair (.+?) \(var 1\) \(var 0\)")


def decode(case_text, comp_pos, prop):
    case_text = re.sub(r"\s+", " ", case_text)
    i = case_text.index("⊢ [")
    j = case_text.index("] ⊢ₕ")
    atoms = split_top(case_text[i + 3:j])
    goal = case_text[j + len("] ⊢ₕ"):].strip()
    m = GOAL_RE.match(goal)
    assert m, goal[:200]
    U = lean(lower(parse_term(m.group(1)), 2))
    T = lean(lower(parse_term(m.group(2)), 3))
    K = lean(lower(parse_term(m.group(3)), 4))
    cx = Ctx(atoms)
    qs = cx.closed_block(U)
    chains = {lean(p): cx.chain(lean(p)) for p in cx.prem}

    def prem_for(x, tag):
        """The premise fact (of `tag`) whose component is `~ x`."""
        for p, (ch, tg) in chains.items():
            if tg == tag and cx.same(ch[comp_pos], x):
                return p, ch
        raise KeyError((x, tag))

    prem_tag = 0 if prop == "sbShOut" else 1
    L = []

    def ih(x, kih):
        p, ch = prem_for(x, prem_tag)
        L.append(f"s_ihk 1 [{p}]")
        L.append(f"inst_front [{', '.join(ch)}]")
        L.append("dis_cc")
        L.append(f"inst_front [{kih}, {U}, {', '.join(qs)}]")
        L.append("dis_cc")
        return ch[comp_pos]

    st = cx.struct(T)
    if st is None:
        # sbSbOut, the variable itself: `r` is the output of a shift premise
        assert prop == "sbSbOut"
        p, ch = next((p, c) for p, (c, tg) in chains.items() if tg == 0)
        ch = list(ch)
        ch[3] = T
        L.append(f"s_ihk 0 [{p}]")
        L.append("dis_cc")
        L.append(f"ha_inst sbShOut at [{p}]")
        L.append("simp only [sbShOutP, SbD, HA.Formula.pat]; (try wb_simp); (try ha_simp)")
        L.append("repeat ha_mp")
        L.append(f"inst_front [{', '.join(ch)}]")
        L.append("dis_cc")
        L.append(f"inst_front [{K}, {U}, {', '.join(qs)}]")
        L.append("dis_cc")
        L.append("ha_hyp")
        return "itself", L
    g, X = st
    X = lean(X)
    if g == 0:
        L.append(f"cs_use sb_varF at [{K}, {U}, {X}, {T}, {', '.join(qs)}]")
        L.append("ha_hyp")
        return "variable", L
    if g == 3:
        L.append(f"cs_use sb_zero at [{K}, {U}, {T}]")
        L.append(f"refine Proves.exI (t := {T}) ?_; try ha_simp")
        L.append("ha_hyp")
        return "zero", L
    if g == 2:
        Tt, a0, _ = cx.third(X)
        a = ih(lean(a0), f"succ ({K})")
        L.append(f"cs_use sb_lamE at [{K}, {lean(Tt)}, {a}, {U}, {X}, {T}]")
        L.append("ha_hyp")
        return "lam", L
    if g in (4, 7, 8):
        a = ih(X, K)
        L.append(f"cs_use sb_un{g} at [{K}, {a}, {U}, {T}]")
        L.append("ha_hyp")
        return f"unary ({g})", L
    if g in (1, 6):
        a0, b0, _ = cx.third(X)
        a = ih(lean(a0), K)
        b = ih(lean(b0), K)
        L.append(f"cs_use sb_bin{g} at [{K}, {a}, {b}, {U}, {X}, {T}]")
        L.append("ha_hyp")
        return f"binary ({g})", L
    if g == 5:
        z0, p2, _ = cx.third(X)
        f0, a0, _ = cx.third(lean(p2))
        z = ih(lean(z0), K)
        f = ih(lean(f0), K)
        a = ih(lean(a0), K)
        L.append(f"cs_use sb_rect at [{K}, {z}, {f}, {a}, {U}, {lean(p2)}, {X}, {T}]")
        L.append("ha_hyp")
        return "rect", L
    raise ValueError(g)


def header():
    return '''import PeanoPlaying.PfSbEx

/-!
# Inputs and outputs of shift and substitution facts are terms

Generated by `scripts/gensbq.py`. A term `t` here is one into which every closed
`u` can be substituted at every index (`Q(t) := ∀k u. Closed u ⊃ ∃y. Sb(k, t, u, y)`).
By induction over derivations: the output of a shift fact (`sbShOut`), and the
input (`sbSbIn`) and output (`sbSbOut`) of a substitution fact are terms.
-/

namespace PC
open HA Rz Rz.DSL D PT
open HA.Tm (var zero succ add mul)
set_option maxRecDepth 100000
'''


def prop_block(name, chain, comp, doc, body):
    return f'''
/-- {doc} -/
def {name}P : HA.Formula :=
  ({chain}{Q.format(C=comp)}) 1

set_option maxHeartbeats 400000000 in
theorem {name}_step : [] ⊢ₕ ∀' (∀' (∀' (∀' (HA.Formula.rule JustRed (.var 3) (.var 2) (.var 1) (.var 0) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ {name}P.pat (.var 0))) ⊃
    (∀' (HA.Formula.fe (.var 4) (.var 3) (.var 2) (.var 0) ⊃ HA.Formula.der JustRed (.var 0))) ⊃
    {name}P.pat (.var 0))))) := by
  simp only [{name}P, SbD, HA.Formula.pat]; wb_simp; ha_simp
  ha_intros
  unfold_red
  ha_split
  all_goals first | ha_cc | skip
{body}
/-- **{doc}** -/
theorem {name} : [] ⊢ₕ ∀' (HA.Formula.der JustRed (.var 0) ⊃ {name}P.pat (.var 0)) :=
  HA.der_ind JustRed {name}P {name}_step
'''


def main():
    trace = len(sys.argv) > 1 and sys.argv[1] == "trace"
    out = header()
    if trace:
        for (name, chain, comp, pos, doc) in PROPS:
            out += prop_block(name, chain, comp, doc,
                              f'  all_goals trace_state\n  all_goals sorry\n')
    else:
        txt = open(TRACE, encoding="utf-8").read()
        # split the trace by theorem: the cases of each step, in order
        blocks = re.split(r"\n(?=⊢ \[)", "\n" + txt)
        cases = [b for b in blocks if b.startswith("⊢ [")]
        counts = [int(c) for c in open(TRACE + ".counts").read().split()]
        k = 0
        for (name, chain, comp, pos, doc), n in zip(PROPS, counts):
            body = ""
            for c in cases[k:k + n]:
                c = c.split("\nC:/")[0].split("\nwarning")[0]
                lbl, L = decode(c, pos, name)
                body += f"  · -- {lbl}\n" + "".join(f"    {l}\n" for l in L)
            k += n
            out += prop_block(name, chain, comp, doc, body)
    out += "\nend PC\n"
    open(OUT, "w", encoding="utf-8").write(out)
    print("ok")


if __name__ == "__main__":
    main()
