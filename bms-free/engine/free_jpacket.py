"""Approximate the effect of (p,1,1) by an entire monochrome packet.

Only proves a lower bound.  A local program uses a dummy root at address
1 (the dummy is absent from the tuple).  All other addresses start at 2.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, expand, fmt, parse, validate
from free_return import Map, accept
from free_triple import G, H, J, K, O, ONE, box2, join, normal, seed, turn_at

U = seed((K,))
assert U
B = parse("000 111 020 333")


def step(a: Row) -> Row:
    return join(a, U)


def chain(k: int) -> Row:
    return tuple((i, i, 0) for i in range(1, k + 1))


@lru_cache(1)
def bound() -> tuple[Row, Row]:
    r = normal(step(ONE) + ((2, 0, 0),))
    return r, normal(step(r))


def valid(t: Row) -> bool:
    """Only the two high coordinates of a J may use the dummy root."""
    validate(ONE + t)
    tags = set()
    for i, (f, g, h) in enumerate(t, 2):
        if f == 1 or (g == 1) != (h == 1) or h in tags:
            return False
        if h == 1:
            tags.add(i)
    return True


def packet(prefix: Row, a: Row, p: int) -> Row:
    """Append a monochrome table a whose first low address is p."""
    return join(prefix + ((p, 0, 0),), a[1:], len(prefix) + 1)


def translate(t: Row, a: Row) -> Row:
    assert valid(t) and a[:1] == ONE and all(c[0] for c in a[1:])
    b = [0, 0]
    q = ()
    for f, g, h in t:
        b.append(len(q) + 1)
        if h == 1:
            q = packet(q, a, b[f])
        else:
            q += ((b[f], b[g], b[h]),)
    return q


def base(a: Row, t: Row, private: bool) -> Row:
    """C or D from the proof. a is a physical copy, not normalized."""
    assert valid(t)
    if private:
        return join(join(a + (H,), U, len(a) + 1), t, len(a) + 1)
    return join(a, t)


def child(t: Row, k: int) -> Row:
    """A step other than exposing an outer J."""
    assert t and t[-1][2] != 1
    q = expand(ONE + t, k)[1:]
    assert valid(q)
    return q


def advance(t: Row, a: Row) -> Row:
    """Replace the last J by a monochrome packet, retaining the dummy."""
    assert valid(t) and t[-1][2] == 1
    q = packet(ONE + t[:-1], a, t[-1][0])[1:]
    assert valid(q)
    return q


class Proof(NamedTuple):
    source: Row
    target: Row
    cert: Map

    def wire(self):
        return self.cert.wire(self.source, self.target)


def compare(s: Row, t: Row, positions, level=0) -> Proof:
    f = (0,) + tuple(positions)
    d = tuple(
        level if 0 < i < len(s) and f[i] != f[i - 1] and f[i] == f[i + 1] else 0
        for i in range(len(s) + 1)
    )
    w = Map(f, d)
    assert accept(s, t, w), (s, t, w)
    return Proof(s, t, w)


def copies(a: Row, t: Row, m: int) -> Row:
    """m H-rooted blocks without the program, one complete block and a last H."""
    root = 1
    b = a
    for _ in range(m + 1):
        old = root
        root = len(b) + 1
        b = join(b + ((0, old, 0),), U, root)
    p = join(b, (t[-1],), root)[-1][0]
    return join(b, t[:-1], root) + ((p, root, 0),)


def witness(t: Row, a: Row, private: bool, m: int):
    """Yield all block comparisons in one cofinal lower-bound step.

    In case C the initial prefix is O U.  In D, a may be any O U^n.
    The input t ends in a J with nonzero internal low parent.
    """
    assert valid(t) and t[-1][2] == 1 and t[-1][0] > 1
    assert private or a == step(ONE)
    assert m >= 0
    p = base(a, t, private)
    q = expand(p, m + 1 + int(not private))
    cut = copies(a, t, m)
    w = 1 + len(U)
    # The C case discards the program of the very first block as well.
    head = len(a) + (0 if private else len(t) - 1)
    block = w + len(t) - 1
    positions = list(range(1, len(a) + 1))
    for j in range(m):
        positions.extend(range(head + block * j + 1, head + block * j + w + 1))
    positions.extend(range(head + block * m + 1, head + block * (m + 1) + 2))
    yield compare(cut, q, positions)
    # The last middle cut replaces its target by the previous middle parent.
    y = expand(cut, 1)
    z = y[: len(cut)]
    yield compare(z, y, range(1, len(z) + 1))
    for _ in range(m):
        n = len(a)
        # Drop the initial a and extract its earlier copy at the next H.
        z2 = a + tuple(
            tuple(1 if u == n + 1 else u - 1 if u > n + 1 else u for u in c) for c in z[n + 1 :]
        )
        yield compare(z2, z, [n + 1] * n + list(range(n + 2, len(z) + 1)), 2)
        z = z2
        a = step(a)
    out = base(a, advance(t, a), True)
    yield compare(out, z, list(range(1, len(z))) + [len(z)] * len(a), 2)


def first(k: int) -> Proof:
    """After box2 and turn, erase D and L_D to obtain the C instance."""
    q = turn_at(box2(expand(B, k), 2, 2), 2)
    a = step(ONE)
    t = (J,) + tuple((i + 1, i + 1, 0) for i in range(1, k + 1))
    return compare(
        base(a, t, False),
        q,
        list(range(1, len(a) + 1)) + [len(a) + 2] + list(range(len(a) + 4, len(q) + 1)),
    )


if __name__ == "__main__":
    r, z = bound()
    print("R", fmt(r))
    print("B", fmt(B))
    print("lower bound", fmt(z))
    for k in range(4):
        w = first(k)
        print(k, fmt(w.source), "<=", fmt(w.target))
