"""A generator for derivation tables over Cantor-coded facts.

`gen(spec)` returns the Lean text of a table: the rules in the DSL of
`Encode.lean` (`<p>Rules`), their meaning `R<P>` with one introduction
lemma per rule, the table formula `Just<P>` with `sat_Just<P>` and
`R<P>.mono`, the folded rules (`<p>RulesF`, `Just<P>_eq`), the fact
predicates, and, inside HA, one introduction lemma `I<P>_<rule>` per rule
and one inversion lemma `inv<P>_<fact>` per listed fact kind.

Rule format: (name, vars, conclusion, premises, sides), with sides as
(DSL, Lean) pairs; terms are written with the code and fact names of the
spec, `SUCC x` and `ZERO`.
"""
import re

BASE_CODES = {  # name: (pattern def, Lean def)
    "bvC": ("k", "pp (pn 0) k"), "pvC": ("a", "pp (pn 1) a"), "zC": ("", "pp (pn 2) (pn 0)"),
    "sC": ("t", "pp (pn 3) t"), "aC": ("t u", "pp (pn 4) (pp t u)"), "mC": ("t u", "pp (pn 5) (pp t u)"),
    "eqC": ("t u", "pp (pn 0) (pp t u)"), "botC": ("", "pp (pn 1) (pn 0)"),
    "andC": ("φ ψ", "pp (pn 2) (pp φ ψ)"), "orC": ("φ ψ", "pp (pn 3) (pp φ ψ)"),
    "impC": ("φ ψ", "pp (pn 4) (pp φ ψ)"), "exC": ("φ", "pp (pn 5) φ"), "allC": ("φ", "pp (pn 6) φ"),
    "cnsC": ("φ G", "ps (pp φ G)"),
}


def tok(e):
    return re.findall(r"\(|\)|[^\s()]+", e)


def parse(ts):
    out = []
    while ts and ts[0] != ")":
        t = ts.pop(0)
        if t == "(":
            sub = parse(ts)
            ts.pop(0)
            out.append(sub)
        else:
            out.append(t)
    return out


def norm(t):
    if isinstance(t, list) and len(t) == 1:
        return norm(t[0])
    if isinstance(t, list):
        return [norm(x) for x in t]
    return t


def tree(e):
    return norm(parse(tok(e)))


class Gen:
    def __init__(self, spec):
        self.s = spec
        self.codes = set(spec.get("codes", BASE_CODES))
        self.facts = spec["facts"]  # name: (vars, tag)
        self.names = self.codes | set(self.facts)
        for (n, vs, *_) in spec["rules"]:
            bad = set(vs.split()) & {"s", "t", "i", "x", "E"}
            assert not bad, f"rule {n}: variables {bad} clash with the table parameters"

    def P(self, name):  # pattern builder name
        return name[:-1] + "P"

    def pat(self, t, ren=lambda v: v):
        t = norm(t)
        if isinstance(t, str):
            if t == "ZERO":
                return "(pn 0)"
            if re.fullmatch(r"\d+", t):
                return f"(pn {t})"
            if t in self.names:
                return self.P(t)
            return f"(pv {ren(t)})"
        h = t[0]
        if h == "SUCC":
            return "(ps " + self.pat(t[1], ren) + ")"
        return "(" + self.P(h) + " " + " ".join(self.pat(x, ren) for x in t[1:]) + ")"

    def lean(self, e):
        return re.sub(r"\(SUCC (\S+)\)", r"(\1 + 1)", e).replace("ZERO", "0")

    def compound(self, t):
        t = norm(t)
        if isinstance(t, str):
            return t in self.names
        return t[0] != "SUCC"

    def H(self, fact):
        """Name of the internal predicate for `fact` (spec `hnames`, else `<Fact>H`)."""
        return self.s.get("hnames", {}).get(fact, fact[:-1].capitalize() + "H")

    def gen(self):
        s = self.s
        p, Pn = s["prefix"], s["Prefix"]
        R = s["rules"]
        o = []
        # fact codes
        for f, (vs, tag) in self.facts.items():
            args = vs.split()
            inner = args[-1]
            for a in reversed(args[:-1]):
                inner = f"sp {a} ({inner})" if " " in inner else f"sp {a} {inner}"
            o.append(f"def {f} ({' '.join(args)} : Nat) : Nat := sp {tag} ({inner})")
        o.append("\nnamespace D\nopen PT")
        for f, (vs, tag) in self.facts.items():
            args = vs.split()
            inner = args[-1]
            for a in reversed(args[:-1]):
                inner = f"pp {a} ({inner})" if " " in inner else f"pp {a} {inner}"
            o.append(f"@[simp] def {self.P(f)} ({' '.join(args)} : PT) : PT := pp (pn {tag}) ({inner})")
        o.append("end D\n")
        o.append(self.rules_block("", "fIs", "fPrem", "fLt"))
        # semantics
        dis = []
        for (n, vs, c, ps, sd) in R:
            conj = [f"x = {self.lean(c)}"] + [f"E ({self.lean(q)})" for q in ps] + [b for _, b in sd]
            body = " ∧ ".join(conj)
            body = f"(∃ {vs}, {body})" if vs.strip() else f"({body})"
            dis.append("  " + body)
        o.append(f"def R{Pn} (E : Nat → Prop) (x : Nat) : Prop :=\n" + " ∨\n".join(dis) + "\n")
        o.append("section Intro\nvariable {E : Nat → Prop}\n")
        N = len(R)
        for idx, (n, vs, c, ps, sd) in enumerate(R):
            hyps = [f"(h{j} : E ({self.lean(q)}))" for j, q in enumerate(ps)] + \
                   [f"(s{j} : {b})" for j, (_, b) in enumerate(sd)]
            args = [f"{{{v} : Nat}}" for v in vs.split()]
            rest = ["rfl"] + [f"h{j}" for j in range(len(ps))] + [f"s{j}" for j in range(len(sd))]
            if vs.strip():
                term = "⟨" + ", ".join(vs.split() + rest) + "⟩"
            else:
                term = rest[0] if len(rest) == 1 else "⟨" + ", ".join(rest) + "⟩"
            nav = (f"iterate {idx} right\n  " if idx > 0 else "") + ("left; " if idx < N - 1 else "")
            o.append(f"theorem R{Pn}.{n} {' '.join(args)} {' '.join(hyps)} :\n    R{Pn} E ({self.lean(c)}) := by\n"
                     f"  unfold R{Pn}; {nav}exact {term}\n")
        o.append("end Intro\n")
        unf = ", ".join(sorted(self.codes | set(self.facts)) + ["sp"])
        o.append(f'''def Just{Pn} : HA.Formula := fOrs ({p}Rules (lv 0) (lv 1) (lv 2) (lv 3)) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sat_Just{Pn} (e : Nat → Nat) : sat e Just{Pn} ↔ R{Pn} (Below (e 3) (e 2) (e 1)) (e 0) := by
  simp [Just{Pn}, {p}Rules, fOrs, fAnds, R{Pn}, Below, {unf}]

theorem R{Pn}.mono : Mono R{Pn} := by
  intro E E' x hE
  unfold R{Pn}
  mono_tac hE

abbrev D{Pn} := Der R{Pn}
''')
        o.append(self.rules_block("F", "fIsF", "fPremF", "fLtH"))
        simp = self.simpset()
        o.append(f'''def Just{Pn}F : HA.Formula := fOrs ({p}RulesF (lv 0) (lv 1) (lv 2) (lv 3)) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Just{Pn}_eq : Just{Pn} = Just{Pn}F := by
  simp [Just{Pn}, Just{Pn}F, {p}Rules, {p}RulesF, fOrs, fAnds, lv, fP, fBeta, fLt, HA.Formula.pair,
    HA.Formula.fe, HA.Formula.beta, HA.Formula.mod, HA.Formula.lt]

theorem rule_Just{Pn} (s t i x : HA.Tm) :
    HA.Formula.rule Just{Pn} s t i x = Just{Pn}F.subst (HA.ruleσ s t i x) := by
  rw [HA.Formula.rule, Just{Pn}_eq]

set_option maxRecDepth 100000 in
theorem mono_Just{Pn} : HA.monoCheck 0 Just{Pn} = true := by decide

namespace D
@[simp] def fDer{Pn} (f : T) : F := fun d => HA.Formula.der Just{Pn} (f d)
''')
        for f, (vs, tag) in self.facts.items():
            args = vs.split()
            if f in self.s.get("hdocs", {}):
                o.append(f"/-- {self.s['hdocs'][f]} -/")
            o.append(f"@[simp] def {self.H(f)} ({' '.join(args)} : PT) : F := buildF ({self.P(f)} {' '.join(args)}) fDer{Pn}")
        o.append("end D\n")
        o.append(f'''macro "{p}_simp" : tactic => `(tactic| simp only [{simp}])

macro "{p}_rule" : tactic => `(tactic| (
  simp only [rule_Just{Pn}, Just{Pn}F, {p}RulesF, fOrs, fOr]
  ha_simp
  try simp only [HA.ruleσ]))

macro "{p}_body" : tactic => `(tactic| (
  simp only [{simp}]
  try ha_simp
  try simp only [HA.ruleσ]
  try ha_simp))
''')
        o += self.intros()
        o += self.invs()
        return "\n".join(o)

    def simpset(self):
        base = ("fEx, fAll, fAnd, fOr, fImp, fEq, fBot, tAdd, tMul, tS, tZ, tN, fAnds, fPF, fEF, letPF, "
                "buildF, fIsF, fPremF, fNot, fLtH, pv, pn, ps, pp, lv, Nat.reduceSub, Nat.reduceAdd, "
                "Nat.sub_zero, Nat.zero_sub")
        extra = [self.P(c) for c in sorted(self.codes)] + [self.P(f) for f in self.facts] + \
                [self.H(f) for f in self.facts] + [f"fDer{self.s['Prefix']}"] + self.s.get("simp_extra", [])
        return base + ", " + ", ".join(extra)

    def rules_block(self, suffix, isF, prem, ltname):
        p = self.s["prefix"]
        o = [f"section Rules{suffix}\nvariable (s t i x : T)\n\nopen D PT in\ndef {p}Rules{suffix} : List F := ["]
        items = []
        for (n, vs, c, ps, sd) in self.s["rules"]:
            sides = [a.replace("fLt", ltname) for a, _ in sd]
            conj = [f"{isF} x {self.pat(tree(c))}"] + [f"{prem} s t i {self.pat(tree(q))}" for q in ps] + sides
            body = conj[0] if len(conj) == 1 else "fAnds [" + ", ".join(conj) + "]"
            pre = "".join(f"fEx fun {v} => " for v in vs.split())
            items.append(f"  -- {n}\n  {pre}{body}")
        o.append(",\n".join(items) + "]\n\nend Rules" + suffix + "\n")
        return "\n".join(o)

    def fact(self, e):
        t = tree(e)
        return t[0], t[1:]

    def intros(self):
        p, Pn = self.s["prefix"], self.s["Prefix"]
        R = self.s["rules"]
        N = len(R)
        out = []
        for idx, (n, vs, c, ps, sd) in enumerate(R):
            gl = []
            facts_out = []
            for (k, args) in [self.fact(c)] + [self.fact(q) for q in ps]:
                o2 = []
                for a in args:
                    if self.compound(a):
                        pt = self.pat(a)
                        pats = [g[1] for g in gl]
                        if pt in pats:
                            o2.append(f"(pv {gl[pats.index(pt)][0]})")
                        else:
                            nm = f"c{len(gl)}"
                            gl.append((nm, pt))
                            o2.append(f"(pv {nm})")
                    else:
                        o2.append(self.pat(a))
                facts_out.append(f"{self.H(k)} {' '.join(o2)}")
            concl, prems = facts_out[0], facts_out[1:]
            sides = [a.replace("fLt", "fLtH") for a, _ in sd]
            binders = vs.split() + [g[0] for g in gl]
            body = concl
            for s_ in reversed([f"fIsF {g[0]} {g[1]}" for g in gl] + prems + sides):
                body = f"fImp ({s_}) ({body})"
            stmt = "".join(f"fAll fun {v} => " for v in binders) + body
            nav = (f"iterate {idx} apply HA.Proves.orI₂\n    " if idx > 0 else "") + \
                  ("apply HA.Proves.orI₁\n    " if idx < N - 1 else "")
            out.append(f'''set_option maxHeartbeats 0 in
theorem I{Pn}_{n} : [] ⊢ₕ ({stmt}) 0 := by
  {p}_simp; ha_intros; ha_split
  ha_build mono_Just{Pn}
  all_goals (
    ha_intros
    {p}_rule
    {nav}{p}_body
    pf_search)
''')
        return out

    def invs(self):
        p, Pn = self.s["prefix"], self.s["Prefix"]
        out = []
        for k in self.s.get("invert", []):
            vs, _ = self.facts[k]
            lvars = [f"x{j}" for j in range(len(vs.split()))]
            cases = []
            for (n, rvs, c, ps, sd) in self.s["rules"]:
                ck, cargs = self.fact(c)
                if ck != k:
                    continue
                bind, conds = {}, []
                for a, lvn in zip(cargs, lvars):
                    a = norm(a)
                    if isinstance(a, str) and a not in self.names and a != "ZERO" and not a.isdigit():
                        if a in bind:
                            conds.append(f"fEq {lvn} {bind[a]}")
                        else:
                            bind[a] = lvn
                    else:
                        conds.append((lvn, a))
                ex = [v for v in rvs.split() if v not in bind]
                ren = lambda v: bind.get(v, v + "'")
                conds2 = [cd if isinstance(cd, str) else f"fIsF {cd[0]} {self.pat(cd[1], ren)}" for cd in conds]
                prems = []
                for q in ps:
                    qk, qargs = self.fact(q)
                    prems.append(f"{self.H(qk)} {' '.join(self.pat(a, ren) for a in qargs)}")
                sides = []
                for a, _ in sd:
                    s_ = a.replace("fLt", "fLtH")
                    if rvs.strip():
                        s_ = re.sub(r"(?<![\w'])(" + "|".join(map(re.escape, rvs.split())) + r")(?![\w'])",
                                    lambda m: ren(m.group(1)), s_)
                    sides.append(s_)
                conj = conds2 + prems + sides
                bodyc = "fEq x0 x0" if not conj else (conj[0] if len(conj) == 1 else "fAnds [" + ", ".join(conj) + "]")
                cases.append("".join(f"fEx fun {v}' => " for v in ex) + bodyc)
            disj = cases[-1]
            for cs in reversed(cases[:-1]):
                disj = f"fOr ({cs}) ({disj})"
            hyp = f"{self.H(k)} {' '.join(f'(pv {v})' for v in lvars)}"
            stmt = "".join(f"fAll fun {v} => " for v in lvars) + f"fImp ({hyp}) ({disj})"
            out.append(f'''set_option maxHeartbeats 0 in
theorem inv{Pn}_{k[:-1]} : [] ⊢ₕ ({stmt}) 0 := by
  {p}_simp; ha_intros; ha_split
  ha_inv
  ha_split
  {p}_rule
  {p}_body
  ha_split
  all_goals first
    | ha_cc
    | (ha_chain
       all_goals pf_search)
''')
        return out


def LT(a, b):
    return (f"fLt {a} {b}", f"{a} < {b}")
