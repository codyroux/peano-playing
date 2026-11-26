"""Decode the constructor cases of lsl_step (PfD8) (after the three inversions) and
emit the IH scripts.  Usage: python declsl.py lsl3.txt > cases.lean"""
import re
import sys
sys.path.insert(0, "d:/prog/peano-playing/scripts")
from gensbq import parse_term, lean, split_top, split_args, Ctx  # noqa: E402

txt = open(sys.argv[1], encoding="utf-8").read()
blocks = [b for b in re.split(r"\n(?=⊢ \[)", "\n" + txt) if b.startswith("⊢ [")]


def atoms_of(b):
    b = re.sub(r"\s+", " ", b)
    j = b.index("] ⊢ₕ")
    return split_top(b[3:j])


out = []
for n, b in enumerate(blocks):
    b = b.split("\nC:/")[0]
    atoms = atoms_of(b)
    N = len(atoms)
    cx = Ctx(atoms)

    def der_at(pos):
        a = atoms[N - 1 - pos]
        assert a.startswith("JustRed.der"), a
        return lean(parse_term(a[len("JustRed.der "):]))

    ya, yb, yd, zu, zw = (der_at(p) for p in (30, 25, 20, 15, 10))
    # rule atoms: (s, t, i) -> inverted fact
    rules = {}
    for a in atoms:
        if a.startswith("JustRed.rule "):
            xs = [lean(parse_term(x)) for x in split_args(a[len("JustRed.rule "):])]
            rules[tuple(xs[:3])] = xs[3]
    # premises: fe s t i p
    prems = []
    for a in atoms:
        if a.startswith("Formula.fe "):
            xs = [lean(parse_term(x)) for x in split_args(a[len("Formula.fe "):])]
            prems.append((tuple(xs[:3]), xs[3]))
    kind = {}
    for sti, p in prems:
        x = rules.get(sti)
        if x is None:
            kind[p] = "main"
        elif cx.same(x, ya):
            kind[p] = "a"
        elif cx.same(x, yb):
            kind[p] = "b"
        elif cx.same(x, yd):
            kind[p] = "d"
        else:
            raise ValueError((sti, x))
    ch = {p: cx.chain(p)[0] for p in kind}

    def block(z):
        for (a, b2, c) in cx.pairs:
            if lean(c) == z and lean(a) == "zero":
                q1 = lean(b2)
        for (a, b2, c) in cx.pairs:
            if lean(c) == q1 and lean(a) == "zero":
                q2 = lean(b2)
        for (a, b2, c) in cx.pairs:
            if lean(c) == q2 and lean(a) == "succ (zero)":
                q3 = lean(b2)
        return [q3, q2, q1, z]

    U = cx.chain(ya)[0][2]
    Wb, Ub = block(zw), block(zu)
    L = []
    for p, kd in kind.items():
        if kd != "main":
            L.append(f"s_ihk {dict(d=0, b=1, a=2)[kd]} [{p}]")
            L.append("dis_cc")

    def sub(kd, inp):
        for p, k2 in kind.items():
            if k2 == kd and cx.same(ch[p][1], inp):
                return p, ch[p]
        raise KeyError((kd, inp))

    for p, kd in kind.items():
        if kd != "main":
            continue
        c = ch[p]
        pa, ca = sub("a", c[1])
        pb, cb = sub("b", ca[3])
        pd, cd = sub("d", c[3])
        L.append(f"s_ihk 4 [{p}]")
        L.append(f"inst_front [{', '.join(c)}]")
        L.append("dis_cc")
        L.append(f"inst_front [{U}, {ca[3]}, {cb[3]}, {cd[3]}]")
        L.append("dis_cc")
        for blk in (Wb, Ub, cd[4:] + [pd], cb[4:] + [pb], ca[4:] + [pa]):
            L.append(f"inst_front [{', '.join(blk)}]")
            L.append("dis_cc")
    L.append("ha_cc")
    out.append("  · -- constructor\n" + "".join(f"    {l}\n" for l in L))
print("".join(out), end="")
