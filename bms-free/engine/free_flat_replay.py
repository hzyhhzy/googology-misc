"""A low replay limit after opening the outer root of a two-target fan.

The epsilon-zero packet computes the supremum of relative words. It is
never substituted into the original input. See free-flat-limit.zh-CN.md.
"""

from __future__ import annotations
from functools import lru_cache

from arithmetic import next_epsilon, times
from free_bms import Row, parse, validate, fmt
from free_colour import Position, group, start
from free_flat_limit import cover
from free_flexible import evaluate, length
from free_forest import Tree
from free_lift import reach, E0, EPS
from free_fan import KAPPA, o
from free_open_high import lift

BASE = next_epsilon(E0)


def replay(p: Row):
    """The low test starts at the final f. Local high blocks are opaque."""
    if len(p) < 4 or len(p[0]) != 2:
        return
    f, u = p[-1]
    if not f >= u > 2 or p[u - 1][1]:
        return
    b = max(g for _, g in p[:-1])
    if not 1 < b < u or p[b - 1][1] != 1 or not (v := cover(p, b)):
        return
    # Ignore all cells inside a closed interval. The only address that
    # may receive low references from outside is its first one.
    hidden = {i for a, c in v.blocks for i in range(a, c + 1)}
    q = (
        ((0, 0),)
        + tuple(
            (0, 0) if i in hidden else (f - u + 2 if f >= u else 0, g)
            for i, (f, g) in enumerate(p[u - 1 : -1], u)
        )
        + ((f - u + 2, 2),)
    )
    trial = reach(q)
    if trial and trial.fixed == EPS:
        return v


def opened(p: Row, b: int, d: Row, full=False):
    """M-count with L_u^{epsilon_0} after the ordinary prefix."""
    body = p[:-1]
    if full:
        body = p[: b - 1] + tuple((a or 1, g) for a, g in p[b - 1 : -1])
    c = group(body, Tree(b, len(body), ()), d)
    end = Position(p[-1][1] - b + 1, start(E0), False)
    z = evaluate(c + (end,))
    return length(z) if body[b - 1][0] else z.state.n


@lru_cache(2048)
def index(p: Row):
    if not (v := replay(p)):
        return
    b = v.root
    y = opened(p, b, BASE, True)
    if y <= BASE:
        return
    if not all(f for f, g in p[b - 1 : -1]) and opened(p, b, BASE) != y:
        return
    a = lift(o.read_standard(y), o.read_standard(BASE))
    if len(a) == 1 and o.cmp(a, KAPPA) > 0:
        return b, a


def solve(p: Row, read=None):
    if not (t := index(p)):
        return
    b, a = t
    w = p[: b - 1]
    if b == 2:
        n = x = w
    elif read and (z := read(w)) and z[1]:
        n, x = z
    else:
        return
    y = o.encode(o.collapse(o.read_standard(x), a, 1, EPS, verify=True))
    return times(n, y), y


if __name__ == "__main__":
    import sys
    from free_solver import read_prefix

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    if v := solve(p, read_prefix):
        print("index", o.show(index(p)[1]))
        print("N", fmt(v[0]))
        print("X", fmt(v[1]))
    else:
        print("OUTSIDE")
