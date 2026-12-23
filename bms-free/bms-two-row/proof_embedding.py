"""Closed proof terms compiled to two-row parent tables. See normalization-hardness.zh-CN.md.

The compiler only builds tables. The evaluator, NF oracle and decoder are separate.
All addresses are 1-based, with 0 denoting no edge.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

Row = tuple[tuple[int, int], ...]
I = ((0, 0),)
H = I + ((1, 1),)


def attach(a: Row, b: Row, at: int = 1) -> Row:
    """Graft every root of b onto at in a by a low edge. at=0 is ordinal sum."""
    n = len(a)
    return a + tuple((p + n if p else at, q + n if q else 0) for p, q in b)


def plus(a: Row, b: Row) -> Row:
    return attach(a, b, 0)


def W(b: Row) -> Row:
    return attach(I, b)


def R(b: Row) -> Row:
    return attach(H, b, 2)


@lru_cache(None)
def marker(level: int) -> Row:
    # R^level(H), a chain with alternating high and low links.
    return I + tuple((j, j if j % 2 else 0) for j in range(1, 2 * level + 2))


def explosion(depth: int, copies: int = 4, *, literal: bool = False) -> Row:
    """The short inputs or, if literal=True, the predicted literal standard forms."""
    if depth < 0 or copies < 2:
        raise ValueError("depth >= 0 and copies >= 2 required")
    e = H
    for _ in range(depth):
        body = attach(e, I)
        for _ in range(copies - 1):
            body = attach(e if literal else I, body)
        e = R(body)
    return e


@dataclass(frozen=True)
class Test:
    """Perfect binary formula with homogeneous levels, ordered from leaves to root."""
    gates: str
    bits: tuple[int, ...]

    def __post_init__(self):
        if (set(self.gates) - set("&|") or len(self.bits) != 2 ** len(self.gates)
                or any(x not in (0, 1) for x in self.bits)):
            raise ValueError("invalid formula")

    def dual(self):
        return Test(self.gates.translate(str.maketrans("&|", "|&")),
                    tuple(1 - b for b in self.bits))

    def truth(self) -> bool:
        v = self.bits
        for g in self.gates:
            op = min if g == "&" else max
            v = tuple(op(x, y) for x, y in zip(v[::2], v[1::2]))
        return bool(v[0])


def threshold(gates: str, *, one_row: bool = False) -> Row:
    t = W(I) if one_row else H
    for g in gates:
        if one_row:
            t = W(plus(t, t)) if g == "&" else attach(t, I)
        else:
            t = R(plus(t, t)) if g == "&" else t + ((1, 1),)
    return t


def formula(f: Test, *, one_row: bool = False) -> Row:
    """No evaluation. Every input bit controls only its own second leaf pointer."""
    v = [I + ((b, 0) if one_row else (1, b),) for b in f.bits]
    for g in f.gates:
        if one_row:
            v = [W(plus(x, y)) if g == "&" else attach(plus(x, y), I)
                 for x, y in zip(v[::2], v[1::2])]
        else:
            v = [R(plus(x, y)) if g == "&" else W(plus(x, y)) + ((1, 1),)
                 for x, y in zip(v[::2], v[1::2])]
    return plus(v[0], threshold(f.gates, one_row=one_row))


def mask(f: Test, payload: Row, m: Row) -> Row:
    """In the standard forest, erase the payload iff f is true."""
    j0 = attach(m, threshold(f.gates))
    a = attach(m, plus(j0, payload))
    b = attach(m, attach(m, formula(f)))
    return plus(a, b)


@dataclass(frozen=True)
class Let:
    arg: Proof
    gaps: tuple[Proof, ...]

    def __post_init__(self):
        if not self.gaps:
            raise ValueError("at least one other proof required")


@dataclass(frozen=True)
class If:
    test: Test
    yes: Proof
    no: Proof


Proof = str | Let | If


def compile_proof(p: Proof) -> tuple[Row, int]:
    """Return a raw table and a syntactic upper bound level. No NF or truth calls."""
    if isinstance(p, str):
        return {"a": H, "b": R(I)}[p], 1
    if isinstance(p, If):
        a, ha = compile_proof(p.yes)
        b, hb = compile_proof(p.no)
        h = max(ha, hb, 1 + 2 * len(p.test.gates))
        left = mask(p.test.dual(), a, marker(h + 1))
        right = mask(p.test, b, marker(h))
        return R(plus(left, right)), h + 4
    a, ha = compile_proof(p.arg)
    gaps = [compile_proof(q) for q in p.gaps]
    h = max(ha, *(d for _, d in gaps))
    s = R(attach(marker(h), a))
    body = attach(s, gaps[0][0])
    for u, _ in gaps[1:]:
        body = W(plus(body, u))
    return R(body), h + 4


def evaluate(p: Proof):
    """Ordinary semantics of a closed product proof, independent of any matrix."""
    if isinstance(p, str):
        return p
    if isinstance(p, If):
        return evaluate(p.yes if p.test.truth() else p.no)
    a = evaluate(p.arg)
    value = (a, evaluate(p.gaps[0]))
    for q in p.gaps[1:]:
        value = (a, (value, evaluate(q)))
    return value


def decode(standard: Row):
    """Read a product proof using only the standard output's forest shape."""
    low = [[] for _ in range(len(standard) + 1)]
    high = [[] for _ in range(len(standard) + 1)]
    for i, (p, q) in enumerate(standard, 1):
        assert not q or q == p
        (high if q else low)[p].append(i)

    def body(i):
        g, = high[i]
        return low[g]

    def contraction(i):
        tag, = body(i)
        x, = low[tag]
        a = proof(x)
        if len(low[i]) == 1:
            return (a, proof(low[i][0]))
        c, u = low[i]
        return (a, (contraction(c), proof(u)))

    def proof(i):
        roots = body(i)
        if not roots:
            return "a"
        if len(roots) == 1:
            c, = roots
            return contraction(c) if high[c] else "b"
        assert len(roots) == 3
        kept, = (r for r in roots if len(low[r]) == 2)
        return proof(low[kept][-1])

    root, = low[0]
    return proof(root)
