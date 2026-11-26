"""Generate PeanoPlaying/PfHornTrue.lean: for every fixed Horn / ∃-Horn fact
definition (`horn.py`, `exhorn.py`), the theorem `<Name>_true`: it holds of the
codes of formulas `f_P` for its parameters and of the code of the lemma
(`hornFm` / `exHornFm`), given an HA proof of the lemma.

The specs are read from the generator scripts (the `horn`/`H`/`exhorn`/`EH`
calls), so they cannot drift from the definitions.
"""
import ast
import glob

SPECS = []
for f in sorted(glob.glob("gen*.py")):
    tree = ast.parse(open(f, encoding="utf-8-sig").read())
    for node in ast.walk(tree):
        if not (isinstance(node, ast.Call) and len(node.args) >= 6):
            continue
        try:
            name = ast.literal_eval(node.args[0])
            params = ast.literal_eval(node.args[2])
            k = ast.literal_eval(node.args[3])
            leaves = ast.literal_eval(node.args[4])
            assert isinstance(name, str) and isinstance(leaves, list) and all(isinstance(x, tuple) for x in leaves)
            cleaves = ast.literal_eval(node.args[5]) if isinstance(node.args[5], ast.List) else None
        except Exception:
            continue
        SPECS.append((name, params, k, leaves, cleaves))
# specs not visible to the parser (loop-generated or hand-written definitions)
for _nm, _j in [("a", 2), ("b", 1), ("c", 0)]:
    SPECS.append((f"ClR3{_nm}H", ["cl", "R"], 4, [("cl", [3]), ("R", [3, 2, 1, 0]), ("cl", [_j])], None))
for _nm, _j in [("a", 5), ("b", 4), ("c", 3)]:
    SPECS.append((f"SbE3{_nm}H", ["R", "sb"], 6, [("R", [5, 4, 3, 2]), ("sb", [0, 1, 5])], [("sb", [0, 2, _j])]))
SPECS.append(("CongFacts", ["wh", "ap"], 5, [("wh", [3, 4]), ("ap", [1, 2, 4]), ("ap", [0, 2, 3]), ("wh", [0, 1])], None))
SPECS.append(("ProjCong", ["wh", "fs"], 4, [("wh", [2, 3]), ("fs", [1, 3]), ("fs", [0, 2]), ("wh", [0, 1])], None))
names = [s[0] for s in SPECS]
assert len(names) == len(set(names)), names


def lst(g):
    return "[" + ", ".join(map(str, g)) + "]"


def pair(P, g):
    return f"(f_{P}, {lst(g)})"


def gen(name, params, k, leaves, cleaves):
    n = len(params)
    ar = {}
    for P, g in leaves + (cleaves or []):
        assert ar.setdefault(P, len(g)) == len(g), (name, P)
    sub = lambda P, g: f"(f_{P}.subst (renσ {lst(g)}))"
    if cleaves is None:
        p = len(leaves) - 1
        prem = "[" + ", ".join(pair(P, g) for P, g in leaves[:p]) + "]"
        FM = f"(hornFm {k} {prem} {pair(*leaves[p])})"
        tail = sub(*leaves[p])
        chain = lambda i: f"(impChain [{', '.join(pair(P, g) for P, g in leaves[i:p])}] {tail})"
        wit = [f"cd {k} {chain(i)}" for i in range(p)]                 # B, R1, …
        wit += [f"cd {k} {sub(P, g)}" for P, g in leaves]                # W0 … Wp
        facts = ["DerSem_cast (an_encF _ {} _) rfl".format(k)] + ["rfl"] * p
        lists = leaves
        depth = [k] * len(leaves)
    else:
        p, q = len(leaves), len(cleaves)
        prem = "[" + ", ".join(pair(P, g) for P, g in leaves) + "]"
        cl = "[" + ", ".join(pair(P, g) for P, g in cleaves) + "]"
        FM = f"(exHornFm {k} {prem} {cl})"
        exf = f"(.ex (andChain {cl}))"
        chain = lambda i: f"(impChain [{', '.join(pair(P, g) for P, g in leaves[i:])}] {exf})"
        andc = lambda j: f"(andChain [{', '.join(pair(P, g) for P, g in cleaves[j:])}])"
        wit = [f"cd {k} {chain(i)}" for i in range(p)] if p > 0 else [f"cd {k} {exf}"]   # Rn (B …)
        wit += [f"cd {k} {sub(P, g)}" for P, g in leaves]                                 # W
        if p > 0:
            wit += [f"cd {k} {exf}"]                                                      # Ex
        wit += [f"cd {k + 1} {andc(0)}"]                                                  # C
        wit += [f"cd {k + 1} {andc(j)}" for j in range(1, q - 1)]                         # C1 …
        if q > 1:
            wit += [f"cd {k + 1} {sub(P, g)}" for P, g in cleaves]                        # V0 …
        facts = ["DerSem_cast (an_encF _ {} _) rfl".format(k)] + ["rfl"] * p + ["rfl"] + ["rfl"] * (q - 1)
        lists = leaves + cleaves
        depth = [k] * p + [k + 1] * q
    for P, g in lists:
        wit += [f"lcode {lst(g[j:])}" for j in range(len(g))]
    for (P, g), dd in zip(lists, depth):
        facts.append(f"DerSem_cast (rf_encF _ {lst(g)} {dd} {ar[P]} (by decide) (by decide) f_{P} b_{P}) rfl")
        facts += ["rfl"] * len(g)
    facts += ["lcf_encF _ _", "pr_complete hpf"]
    binders = " ".join(f"f_{P}" for P in params)
    bnd = " ".join(f"(b_{P} : fmBnd {ar[P]} f_{P} = true)" for P in params)
    evs = " ".join(f"(e_{P} : e {n - i} = cd {ar[P]} f_{P})" for i, P in enumerate(params))
    args = " ".join(f"(pv (lv {i}))" for i in range(n + 1))
    rw = ", ".join(["e_L"] + [f"e_{P}" for P in params])
    term = ",\n    ".join(wit + facts)
    return (f"set_option maxHeartbeats 4000000 in\n"
            f"theorem {name}_true ({binders} : HA.Formula) {bnd}\n"
            f"    (hpf : [] ⊢ₕ {FM}) (e : Nat → Nat) {evs}\n"
            f"    (e_L : e 0 = cd 0 {FM}) :\n"
            f"    sat e ({name} {args} {n + 1}) := by\n"
            f"  simp only [{name}]; fact_simp\n"
            f"  simp only [{rw}]\n"
            f"  exact ⟨{term}⟩\n")


def main():
    body = "\n".join(gen(*s) for s in SPECS)
    out = ("import PeanoPlaying.PfHorn\n\n/-!\n# Truth of the fixed Horn facts\n\nGenerated by "
       "`scripts/genhorntrue.py`. For each fixed fact definition `X` (Horn or ∃-Horn,\n"
       f"{len(SPECS)} of them), `X_true`: `X` holds of the codes `cd d f_P` of its parameters and of\n"
       "the code of the lemma `hornFm …` / `exHornFm …`, given an HA proof of the lemma.\n"
       "Parameters are `lv 0 …` and the lemma code `lv n` at depth `n + 1`.\n-/\n\n"
       "namespace PC\nopen HA Rz Rz.DSL D PT\n\n" + body + "\nend PC\n")
    open("../PeanoPlaying/PfHornTrue.lean", "w", encoding="utf-8").write(out)
    print(len(SPECS), "specs:", " ".join(names))


if __name__ == "__main__":
    main()
