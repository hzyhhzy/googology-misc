"""Three-row external words J=(0,b,b) with ordinal length.

A positive prefix can be attached to the head of any nonempty table via
H=(0,1,0). A final (p,1,0) can replay a suffix on the first-root branch.
See free-jword.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple
from arithmetic import graft, times, times_power, translate
from free_bms import Row, fmt, marked, parse, validate
from free_epsilon import iterate
from free_exterior import types
from free_frontier import diff
from free_triple import H, ONE, join, normal, seed


class Plan(NamedTuple):
    root: int
    first: int
    base: Row
    length_table: Row
    replay: int = 0


class Answer(NamedTuple):
    rank: Row
    red: Row
    steps: Row


def pure(p: Row, i: int, b: int):
    """i is the first suffix column (1-based), b is the earlier root."""
    if not 1 <= b < i <= len(p) or p[i - 1] != (0, b, b):
        return
    if any(0 < v < i and v != b for c in p[i - 1 :] for v in c):
        return
    if not types(p, i, lambda c: "J" if c == (0, b, b) else None):
        return
    return tuple(tuple(v - i + 1 if v >= i else 0 for v in c) for c in p[i - 1 :])


def plans(p: Row):
    if not p or len(p[0]) != 3 or len(p) < 3:
        return
    for i, (f, g, b) in enumerate(p, 1):
        if f or not b or g != b or i <= b + 1 or (b > 1 and p[b - 1] != H):
            continue
        w = p[b : i - 1]
        if any(not c[0] or any(0 < v < b for v in c) for c in w):
            continue
        if not (u := seed(translate(w, 1 - b))):
            continue
        if q := pure(p, i, b):
            yield Plan(b, i, u, q)
        a = p[-1][0]
        if b == 1 and a >= i and p[-1][1:] == (1, 0) and (q := pure(p[:-1], i, b)):
            yield Plan(b, i, u, q, a - i + 1)


@lru_cache(4096)
def level(u: Row, x: Row):
    return normal(join(x, u) + ((len(x) + 1, 0, 0),))


def evaluate(z: Plan, read, n: Row = ONE, x: Row = ONE):
    """Only call the external solver on the shorter body, never on a larger graft."""
    q = z.length_table
    head = normal(ONE + z.base) if z.root == 1 else x
    if z.replay:
        q = graft(q, head, z.replay)
        if not marked(q):
            return
        steps = normal(q)
    elif not (steps := read(q)):
        return
    y = iterate(level(z.base, x), diff(ONE, steps))
    total = times(n, y)
    if z.replay:
        total = times_power(total, ONE)
    return Answer(total, head, steps)


def routes(p: Row, read, red):
    for z in plans(p):
        n = x = ONE
        if z.root > 1:
            a = p[: z.root - 1]
            if not (n := read(a)) or not (x := red(a, n)):
                continue
        if ans := evaluate(z, read, n, x):
            yield ans, z


if __name__ == "__main__":
    from free_solver import normalize, simple_red
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)

    def read(q):
        v = normalize(q)
        return v.answer if v else None

    result = next(routes(p, read, simple_red), None)
    if result:
        ans, z = result
        print("N", fmt(ans.rank), "X", fmt(ans.red), "J", fmt(ans.steps))
    else:
        print("OUTSIDE")
