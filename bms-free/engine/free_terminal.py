"""One final high return to column one, read between two one-root tables.

The bounds are obtained by a pair of weighted sweeps in the opened prefix.
See free-terminal.zh-CN.md.
"""

from __future__ import annotations

from free_bms import Row, validate, parse, fmt
from free_decide import opened
from free_demote import certified
from free_fan import o, Sweep, KAPPA, trace
from parents import standard


def coefficient(q: Row, s: int, weight):
    scan = Sweep()
    for i, (f, g) in enumerate(q[1:], 2):
        scan.enter(i, f, KAPPA if g else o.ONE)
    return scan.enter(len(q) + 1, s, weight, rigid=False)


def envelope(q: Row, s: int):
    """Least strict epsilon bound closed under the terminal low trials."""
    if not o.level(coefficient(q, s, o.ONE)):
        return
    a = coefficient(q, s, KAPPA)
    x = trace(q)[-1].x
    y = o.encode(o.collapse(x, a, 1, o.ONE, verify=True))
    assert standard(y)
    return y


def endpoints(p: Row):
    if len(p) < 4 or len(p[0]) != 2:
        return
    f, g = p[-1]
    if g != 1 or f < 3 or any(h == 1 for _, h in p[:-1]):
        return
    inner = opened(p[:-1])
    if not inner.marks:
        return
    q = inner.table
    lower = tuple((u, v if v <= 1 else 0) for u, v in q)
    lo = envelope(lower, f - 1)
    if lo is None:
        return
    if q == lower:
        return lo, lo
    upper = certified(q, (i for i, (_, h) in enumerate(q, 1) if h > 1))
    if upper is None:
        return
    hi = envelope(upper, f - 1)
    if hi is not None:
        assert lo <= hi, (p, lo, hi)
        return lo, hi


def solve(p: Row):
    v = endpoints(p)
    if v and v[0] == v[1]:
        return v[0]


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    r = endpoints(p)
    if not r:
        print("OUTSIDE")
    elif r[0] == r[1]:
        print(fmt(r[0]))
    else:
        print(fmt(r[0]), "<=", fmt(p), "<=", fmt(r[1]))
