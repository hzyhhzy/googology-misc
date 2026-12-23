"""A terminal high return via an ordered tree of arbitrary depth.

See free-projective-terminal.zh-CN.md. All estimates are computed in
the ordinal notation system used for two-row standard tables.
"""

from __future__ import annotations

from functools import lru_cache
from free_bms import Row, fmt, parse, validate
from free_fan import o, KAPPA
from free_projective import plan, run, CLOSED, D


@lru_cache(8192)
def solve(p: Row):
    if (
        len(p) < 4
        or len(p[0]) != 2
        or p[-1][1] != 1
        or p[-1][0] <= 2
        or any(g == 1 for _, g in p[1:-1])
        or not any(a == 1 for a, b in p[1:-1])
    ):
        return
    # Remove the first column and use a final low probe. The second
    # original column is now the root of q.
    q = (
        ((0, 0),)
        + tuple(tuple(max(0, t - 1) for t in col) for col in p[2:-1])
        + ((p[-1][0] - 1, 0),)
    )
    structure = plan(q)
    if structure is None or structure.links:
        return
    r = q[-1][0]
    while q[r - 1][1] != 1:
        r = q[r - 1][1]
        assert r

    def response(t, mark, lower=False):
        return run(q, 1, t, mark, root=r, lower=lower)[-1].change

    # An expression that can be approached from below must agree
    # with the exact formal upper estimate.
    lo = response(KAPPA, 1, True)
    if o.cmp(lo.value, KAPPA) <= 0 or lo != response(KAPPA, 1):
        return
    prefix = run(q[:-1], 1, o.ONE, 0)[-1]
    y = prefix.head.advance(lo)
    if o.cmp(prefix.both.value, y.value) >= 0:
        return
    # Simultaneously enlarge the child's weight and the last low
    # input. An attained endpoint equal to y does not give a bound.
    a = response(y.opened(0), D)
    if o.cmp(a.value, y.value) > 0 or (a.value == y.value and a.depth == CLOSED):
        return
    return o.encode(y.value)


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    a = solve(p)
    print(fmt(a) if a else "UNKNOWN")
