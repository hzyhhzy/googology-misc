"""Terminal high return through a shorter table of arbitrary height.

The suffix may have arbitrary internal parents. Only its low returns to
column 1 are detached. See free-terminal-cut.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from arithmetic import log_head, next_epsilon, times
from free_bms import Row, fmt, parse, validate


class Cut(NamedTuple):
    s: int
    inner: Row


class Answer(NamedTuple):
    n: Row
    x: Row
    s: int
    test: str


def cuts(p: Row):
    if len(p) < 3 or len(p[0]) < 2:
        return
    a, g, *rest = p[-1]
    if g != 1 or any(rest) or a < 2:
        return
    start = len(p)
    marked = False
    for s in range(len(p) - 1, 1, -1):
        f, *upper = p[s - 1]
        start = min(start, s, *(i for i in upper if i), f if f > 1 else s)
        marked |= f == 1
        if s <= a and s == start and marked:
            yield Cut(
                s,
                tuple(tuple(max(0, t - s + 1) for t in col) for col in p[s - 1 : -1])
                + ((a - s + 1, 1, *rest),),
            )


def dominates(p, cut, x, read):
    """Certify that the outer iteration strictly passes the initial inner count."""
    s, t = cut
    if p[s - 1][0] == 1:
        return "root"
    if not (old := read(t[:-1])):
        return
    r = old[1] or old[0]
    if r < next_epsilon(x):
        return "prefix"
    y = read(p[:-1])
    if y and y[1] and r < next_epsilon(y[1]):
        return "marked"
    single = t[:-1] + ((t[-1][0], 0, *t[-1][2:]),)
    z = read(single)
    if z and z[1] and z[1] >= times(r, r):
        return "replay"


@lru_cache(8192)
def solve(p: Row, read):
    for cut in cuts(p):
        s, t = cut
        v = read(t)
        if not v or v[0] != v[1]:
            continue
        lam = v[0]
        assert log_head(lam) == lam
        pref = read(p[: s - 1])
        if not pref or (pref[1] or pref[0]) >= lam:
            continue
        if why := dominates(p, cut, pref[1] or p[:1], read):
            return Answer(times(pref[0], lam), lam, s, why)


if __name__ == "__main__":
    from sys import argv
    from free_solver import read_prefix

    p = parse(" ".join(argv[1:]))
    validate(p)
    if v := solve(p, read_prefix):
        print("N", fmt(v.n))
        print("X", fmt(v.x))
        print("cut", v.s, v.test)
    else:
        print("OUTSIDE")
