import re
from rules_spec import R, LT

NAMES = "otF ofF ctF pfF ocF ioF eoF bvC pvC zC sC aC mC eqC botC andC orC impC exC allC cnsC".split()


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


def pat(tree):
    if isinstance(tree, str):
        if tree == "ZERO":
            return "(pn 0)"
        if tree in NAMES:
            return tree[:-1] + "P"
        return f"(pv {tree})"
    if len(tree) == 1:
        return pat(tree[0])
    h = tree[0]
    if h == "SUCC":
        return "(ps " + pat(tree[1]) + ")"
    return "(" + h[:-1] + "P " + " ".join(pat(x) for x in tree[1:]) + ")"


def ptn(e):
    return pat(parse(tok(e)))


def lean(e):
    return e.replace("(SUCC d)", "(d + 1)").replace("ZERO", "0")


def rules_block(suffix, isF, prem, ltname):
    o = [f"section Rules{suffix}\nvariable (s t i x : T)\n\nopen D PT in\ndef pfRules{suffix} : List F := ["]
    items = []
    for (n, vs, c, ps, sd) in R:
        sides = [a.replace("fLt", ltname) for a, _ in sd]
        conj = [f"{isF} x {ptn(c)}"] + [f"{prem} s t i {ptn(q)}" for q in ps] + sides
        body = conj[0] if len(conj) == 1 else "fAnds [" + ", ".join(conj) + "]"
        pre = "".join(f"fEx fun {v} => " for v in vs.split())
        items.append(f"  -- {n}\n  {pre}{body}")
    o.append(",\n".join(items) + "]\n\nend Rules" + suffix + "\n")
    return "\n".join(o)


out = [rules_block("", "fIs", "fPrem", "fLt")]
open("rulesF.lean", "w", encoding="utf-8").write(rules_block("F", "fIsF", "fPremF", "fLtF"))

# Lean semantics
dis = []
for (n, vs, c, ps, sd) in R:
    conj = [f"x = {lean(c)}"] + [f"E ({lean(p)})" for p in ps] + [b for _, b in sd]
    body = " ∧ ".join(conj)
    body = f"(∃ {vs}, {body})" if vs.strip() else f"({body})"
    dis.append("  " + body)
out.append("def RPf (E : Nat → Prop) (x : Nat) : Prop :=\n" + " ∨\n".join(dis) + "\n")
# intro lemmas
out.append("section Intro\nvariable {E : Nat → Prop}\n")
N = len(R)
for idx, (n, vs, c, ps, sd) in enumerate(R):
    hyps = [f"(h{j} : E ({lean(p)}))" for j, p in enumerate(ps)] + [f"(s{j} : {b})" for j, (_, b) in enumerate(sd)]
    args = [f"{{{v} : Nat}}" for v in vs.split()]
    rest = ["rfl"] + [f"h{j}" for j in range(len(ps))] + [f"s{j}" for j in range(len(sd))]
    if vs.strip():
        term = "⟨" + ", ".join(vs.split() + rest) + "⟩"
    else:
        term = rest[0] if len(rest) == 1 else "⟨" + ", ".join(rest) + "⟩"
    nav = (f"iterate {idx} right\n  " if idx > 0 else "") + ("left; " if idx < N - 1 else "")
    out.append(f"theorem RPf.{n} {' '.join(args)} {' '.join(hyps)} :\n    RPf E ({lean(c)}) := by\n  unfold RPf; {nav}exact {term}\n")
out.append("end Intro\n")
open("rules.lean", "w", encoding="utf-8").write("\n".join(out))
print(len(R))
