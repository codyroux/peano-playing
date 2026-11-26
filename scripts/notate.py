"""Rewrite internal-formula statements `⊢ₕ (…) 0` to the `ₕ` notation.

`fAll fun x => fAll fun y => b`  ~>  `∀ₕ x y, b`   (likewise `fEx`/`∃ₕ`)
`fImp a b` ~> `a →ₕ b`, `fAnd` ~> `∧ₕ`, `fOr` ~> `∨ₕ`, `fEq` ~> `=ₕ`,
`fLtH` ~> `<ₕ`, `fBot` ~> `⊥ₕ`.

Usage: `python notate.py FILE...` rewrites in place; `notate(src)` is used by the
generators. Idempotent: already-notated statements are left alone.
"""
import re
import sys

TOK = re.compile(r"\s*(\(|\)|\[|\]|,|=>|[^\s()\[\],]+)")

BIN = {"fImp": ("→ₕ", 25, "r"), "fOr": ("∨ₕ", 30, "r"), "fAnd": ("∧ₕ", 35, "r"),
       "fEq": ("=ₕ", 50, "n"), "fLtH": ("<ₕ", 50, "n")}
BIND = {"fAll": "∀ₕ", "fEx": "∃ₕ"}


def tokenize(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            break
        out.append(m.group(1))
        i = m.end()
    return out


class P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        self.i += 1
        return self.t[self.i - 1]

    def expr(self):
        items = []
        while self.peek() not in (None, ")", "]", ","):
            if self.peek() == "fun":
                self.take()
                vs = []
                while self.peek() != "=>":
                    vs.append(self.take())
                self.take()
                items.append(("fun", vs, self.expr()))
            else:
                items.append(self.atom())
        if not items:
            raise ValueError("empty expression")
        return items[0] if len(items) == 1 else ("app", items[0], items[1:])

    def atom(self):
        tk = self.take()
        if tk == "(":
            e = self.expr()
            assert self.take() == ")"
            return e
        if tk == "[":
            es = []
            if self.peek() != "]":
                es.append(self.expr())
                while self.peek() == ",":
                    self.take()
                    es.append(self.expr())
            assert self.take() == "]"
            return ("list", es)
        return ("id", tk)


def conv(e):
    k = e[0]
    if k == "id":
        return ("bot",) if e[1] == "fBot" else e
    if k == "list":
        return ("list", [conv(x) for x in e[1]])
    if k == "fun":
        return ("fun", e[1], conv(e[2]))
    _, h, args = e
    if h[0] == "id":
        n = h[1]
        if n in BIND and len(args) == 1 and args[0][0] == "fun":
            vs, b = args[0][1], conv(args[0][2])
            if b[0] == "bind" and b[1] == BIND[n]:
                return ("bind", BIND[n], vs + b[2], b[3])
            return ("bind", BIND[n], vs, b)
        if n in BIN and len(args) == 2:
            return ("bin", n, conv(args[0]), conv(args[1]))
    return ("app", conv(h), [conv(a) for a in args])


def show(e, prec=0, tail=True):
    """`prec`: the binding power the context needs; `tail`: nothing follows."""
    k = e[0]
    if k == "id":
        return e[1]
    if k == "bot":
        return "⊥ₕ"
    if k == "list":
        return "[" + ", ".join(show(x) for x in e[1]) + "]"
    if k == "fun":
        s = f"fun {' '.join(e[1])} => {show(e[2])}"
        return s if tail and prec <= 0 else f"({s})"
    if k == "bind":
        s = f"{e[1]} {' '.join(e[2])}, {show(e[3])}"
        return s if tail else f"({s})"
    if k == "bin":
        op, p, assoc = BIN[e[1]]
        lp, rp = (p + 1, p) if assoc == "r" else (p + 1, p + 1)
        paren = p < prec
        t = True if paren else tail
        s = f"{show(e[2], lp, False)} {op} {show(e[3], rp, t)}"
        return f"({s})" if paren else s
    # application: arguments are atomic
    parts = [show(e[1], 1024, False)]
    for j, a in enumerate(e[2]):
        last = j == len(e[2]) - 1
        if a[0] == "fun" and last and tail and prec <= 0:
            parts.append(show(a, 0, True))
        elif a[0] in ("app", "bin", "bind", "fun"):
            parts.append("(" + show(a) + ")")
        else:
            parts.append(show(a, 1024, False))
    s = " ".join(parts)
    return f"({s})" if prec > 1000 else s


def split0(s):
    """Split at spaces outside parentheses/brackets."""
    out, cur, d = [], "", 0
    for c in s:
        if c in "([":
            d += 1
        elif c in ")]":
            d -= 1
        if c == " " and d == 0:
            out.append(cur)
            cur = ""
        else:
            cur += c
    out.append(cur)
    return out


def pack(words, first, indent, width, sep=" "):
    lines, cur = [], ""
    col = first
    for w in words:
        add = (sep if cur else "") + w
        if cur and col + len(cur) + len(add) > width:
            lines.append(cur.rstrip())
            cur, col = w, indent
        else:
            cur += add
    lines.append(cur)
    return lines


def glue(words):
    """Keep a function head on the same line as a following list argument."""
    out = []
    for w in words:
        if out and (w.startswith("[") or w in ("→ₕ", "∨ₕ", "∧ₕ")):
            out[-1] += " " + w
        else:
            out.append(w)
    return out


def brk_commas(line, indent, width):
    """Break an overlong line after the commas of its outermost list."""
    depth, mind, pos = 0, None, []
    for k, c in enumerate(line):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif c == "," and line[k + 1:k + 2] == " ":
            if mind is None or depth < mind:
                mind, pos = depth, [k]
            elif depth == mind:
                pos.append(k)
    if not pos:
        return [line]
    pieces, last = [], 0
    for k in pos:
        pieces.append(line[last:k + 1])
        last = k + 2
    pieces.append(line[last:])
    out = []
    for pc in pack(pieces, 0, indent, width):
        if indent + len(pc) > width and pc != line:
            sub = brk_commas(pc, indent + 2, width)
            out += [sub[0]] + ["  " + x for x in sub[1:]]
        else:
            out.append(pc)
    return out


def brk(it, indent, width):
    if indent + len(it) <= width:
        return [it]
    out = []
    for k, ln in enumerate(pack(glue(split0(it)), indent, indent + 2, width)):
        pre = "  " if k else ""
        if indent + len(pre) + len(ln) > width:
            cs = brk_commas(ln, indent + len(pre) + 2, width)
            out += [pre + cs[0]] + [pre + "  " + c for c in cs[1:]]
        else:
            out.append(pre + ln)
    return out


def layout(e, first, indent=4, width=100):
    """One line if it fits; else `∀ₕ xs,` then the `→ₕ`-chain packed between premises,
    and an overlong `∨ₕ`-chain conclusion with one disjunct per line."""
    one = show(e)
    if first + len(one) + 9 <= width:
        return one
    head = ""
    if e[0] == "bind" and e[1] == "∀ₕ":
        head = f"∀ₕ {' '.join(e[2])},"
        e = e[3]
    prem = []
    while e[0] == "bin" and e[1] == "fImp":
        prem.append(show(e[2], 26, False) + " →ₕ")
        e = e[3]
    concl = show(e)
    if indent + len(concl) > width and e[0] == "bin" and e[1] == "fOr":
        cs = []
        while e[0] == "bin" and e[1] == "fOr":
            cs.append(show(e[2], 31, False) + " ∨ₕ")
            e = e[3]
        cs.append(show(e, 30, True))
    else:
        cs = [concl]
    if all(indent + len(x) <= width for x in prem):
        lines = pack(prem, indent, indent, width) if prem else []
    else:
        lines = [l for x in prem for l in brk(x, indent, width)]
    if len(cs) == 1 and lines and indent + len(lines[-1]) + 1 + len(cs[0]) <= width:
        lines[-1] += " " + cs[0]
    else:
        lines += [l for x in cs for l in brk(x, indent, width)]
    nl = "\n" + " " * indent
    return (head + nl if head else "") + nl.join(lines)


STMT = re.compile(r"⊢ₕ \(")


def notate(src):
    out, pos = [], 0
    for m in STMT.finditer(src):
        if m.start() < pos:
            continue
        i = m.end()
        depth = 1
        j = i
        while depth:
            c = src[j]
            depth += c == "("
            depth -= c == ")"
            j += 1
        inner = src[i:j - 1]
        if not src[j:].startswith(" 0"):
            continue
        try:
            p = P(tokenize(inner))
            e = p.expr()
            if p.peek() is not None:
                continue
        except (ValueError, AssertionError, IndexError):
            continue
        line_start = src.rfind("\n", 0, m.start()) + 1
        first = m.start() - line_start + 4
        out.append(src[pos:i])
        out.append(layout(conv(e), first))
        pos = j - 1
    out.append(src[pos:])
    return "".join(out)


if __name__ == "__main__":
    for f in sys.argv[1:]:
        s = open(f, encoding="utf-8").read()
        open(f, "w", encoding="utf-8").write(notate(s))
