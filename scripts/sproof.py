"""Explicit-instantiation proofs with named variables (used by genrx.py).

A proof is a list of steps over a context of named object variables (the
universal binders of the statement, then the witnesses opened so far).  The
generator turns names into de Bruijn indices (`var k`), so the Lean proof is
`s_use lemma at [var k, …]` / `s_open n` lines that never mention an index by hand.

Steps:
  ("use", lemma, [arg, …])      instantiate and discharge premises syntactically
  ("back", lemma, [arg, …])     the same, but the last premise becomes the goal
  ("ih", [arg, …])              instantiate the (first) universal hypothesis
  ("open", [name, …])           open that many ∃ (outermost first), split the ∧
  ("split",)                    split a conjunction at the front (s_open 0)
  ("have", lemma)               add a closed lemma (no binders)
  ("lean", "text")              raw tactic line(s)
  ("ex", [arg, …])              provide the witnesses of an ∃ goal, in order
Arguments: a name, an integer (numeral), or "!text" (raw Lean term).
"""


def num(n):
    t = "zero"
    for _ in range(n):
        t = f"succ ({t})" if t != "zero" else "succ zero"
    return t


class Proof:
    def __init__(self, binders, start=None):
        self.ctx = list(binders)  # outermost first
        self.lines = list(start) if start is not None else ["s_simp; ha_intros"]
        if start is not None or binders:
            self.note()

    def note(self):
        self.lines.append("-- " + " ".join(f"{n}={self.ix(n)}" for n in reversed(self.ctx)))

    def ix(self, name):
        # innermost occurrence (names may be shadowed: avoid)
        for i in range(len(self.ctx) - 1, -1, -1):
            if self.ctx[i] == name:
                return len(self.ctx) - 1 - i
        raise KeyError(name)

    def term(self, a):
        if isinstance(a, tuple):
            op = a[0]
            if op == "S":
                return f"succ ({self.term(a[1])})"
            f = {"+": "add", "*": "mul"}[op]
            return f"{f} ({self.term(a[1])}) ({self.term(a[2])})"
        if isinstance(a, int):
            return num(a)
        if a.startswith("!"):
            return a[1:]
        return f"var {self.ix(a)}"

    def step(self, s):
        k = s[0]
        if k == "use":
            _, lem, args = s
            self.lines.append(f"s_use {lem} at [{', '.join(self.term(a) for a in args)}]")
        elif k == "back":
            _, lem, args = s
            self.lines.append(f"s_back' {lem} at [{', '.join(self.term(a) for a in args)}]")
        elif k == "ihk":
            self.lines.append(f"s_ihk {s[1]} [{', '.join(self.term(a) for a in s[2])}]")
        elif k == "app":
            self.lines.append(f"s_app [{', '.join(self.term(a) for a in s[1])}]")
        elif k == "ind":
            # plain induction on the first context variable: (base steps, step steps)
            _, base, stp = s
            self.lines.append("apply Proves.ind")
            for ctx, br in [(self.ctx[1:], base), (self.ctx, stp)]:
                sub = Proof(ctx, start=["try ha_simp", "ha_intros"]).run(br)
                self.lines.append("· " + sub.lines[0])
                self.lines.extend("  " + l for l in sub.lines[1:])
        elif k == "cases":
            brs = s[1]
            for i, br in enumerate(brs):
                sub = Proof(self.ctx, start=[]).run(br)
                body = [l for l in sub.lines]
                if body and body[0].startswith("--"):
                    body = body[1:]
                if i < len(brs) - 1:
                    self.lines.append("apply Proves.orL")
                    self.lines.append("· " + body[0])
                    self.lines.extend("  " + l for l in body[1:])
                else:
                    self.lines.extend(body)
        elif k == "ih":
            self.lines.append(f"s_ih [{', '.join(self.term(a) for a in s[1])}]")
        elif k == "open":
            names = s[1]
            for n in names:
                if n in self.ctx:
                    raise ValueError(f"name reused: {n}")
            self.lines.append(f"s_open {len(names)}")
            self.ctx.extend(names)
            self.note()
        elif k == "intros":
            # `ha_intros` on a continuation goal: names of the new object variables
            for n in s[1]:
                if n in self.ctx:
                    raise ValueError(f"name reused: {n}")
            self.lines.append("ha_intros")
            self.ctx.extend(s[1])
            self.note()
        elif k == "split":
            self.lines.append("s_open 0")
        elif k == "have":
            self.lines.append(f"s_have {s[1]}")
        elif k == "lean":
            self.lines.extend(s[1].split("\n"))
        elif k == "ex":
            for a in s[1]:
                self.lines.append(f"refine Proves.exI (t := {self.term(a)}) ?_; ha_simp")
        else:
            raise ValueError(k)
        return self

    def run(self, steps):
        for s in steps:
            self.step(s)
        return self

    def text(self, indent="  "):
        return "\n".join(indent + l for l in self.lines)


def theorem(name, doc, binders, stmt, steps, heartbeats=4000000, ctx=None, start=None):
    p = Proof(ctx if ctx is not None else binders, start=start).run(steps)
    d = f"/-- {doc} -/\n" if doc else ""
    return (f"set_option maxHeartbeats {heartbeats} in\n{d}theorem {name} : [] ⊢ₕ (∀ₕ {' '.join(binders)},\n"
            f"    {stmt}) 0 := by\n{p.text()}\n")
