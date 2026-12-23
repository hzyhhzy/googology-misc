"""The third diagonal as the limit of stable finite repetitions.

The prefix preceding s may be any table of rank below D. The terminal
cut copies column u and its suffix. See free-stable-period.zh-CN.md.
"""

from __future__ import annotations

from typing import NamedTuple
from free_bms import Row, fmt, parse, validate
from free_box import window, Box
from free_deferred import witness
from parents import diagonal

D = diagonal(2, 3)
SOURCE = ((0, 0), (0, 0), (2, 2), (3, 3))


class Bound(NamedTuple):
    s: int
    u: int
    table: Row
    intervals: tuple[tuple[int, int], ...]


def isolate(p: Row, s: int, u: int):
    """Cover positive local low instructions of high packets to 1.

    Include the terminal low parent in the test for incoming edges.
    Intervals lie strictly on one side of the seam.
    """
    need = {i for i, (f, g) in enumerate(p, 1) if i > s and g == 1 and f >= s}
    if not need:
        return ()
    last = [0] * len(p)
    for i, (f, _) in enumerate(p, 1):
        last[f] = i
    out = []
    for a in range(s + 1, len(p)):
        if not need:
            break
        if a == u:
            continue
        if a > min(need):
            return
        reach = a
        end = 0
        for b in range(a, u if a < u else len(p)):
            if 1 < p[b - 1][0] < a:
                break
            if b > a:
                reach = max(reach, last[b])
            if reach <= b:
                end = b
        if min(need) <= end:
            out.append((a, end))
            need.difference_update(range(a, end + 1))
    return None if need else tuple(out)


def strip(p: Row, u: int):
    """Remove early high edges to u when a single prefix window suffices."""
    j = max((i for i, (_, g) in enumerate(p[:-1], 1) if g == u), default=0)
    if not j:
        return p
    for k in range(j, len(p)):
        if any(u < t <= k for c in p[k:] for t in c):
            continue
        if Box(p[:k], u, u).valid():
            return window(p, u, u, k)


def certificate(p: Row) -> Bound | None:
    if len(p) < 4 or len(p[0]) != 2:
        return
    u = p[-1][1]
    if u < 3:
        return
    s = p[u - 1][1]
    if s < 2 or p[s - 1][1] or p[s - 1][0] > 1:
        return
    q = strip(p, u)
    if q is None or any(1 < f < s or g not in (0, 1, s) for f, g in q[s:-1]) or 1 < q[-1][0] < s:
        return
    iv = isolate(q, s, u)
    if iv is None or witness(SOURCE, q, (0, 1, s, u, len(q))) is None:
        return
    return Bound(s, u, q, iv)


def solve(p: Row, read=None) -> Row | None:
    if v := certificate(p):
        if v.s > 2:
            if read is None:
                from free_solver import read_prefix

                read = read_prefix
            t = read(p[: v.s - 1])
            if not t or t[0] >= D:
                return
        return D


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    if v := certificate(p):
        print("start", v.s, "repeat", v.u, "intervals", v.intervals)
        print("table", fmt(v.table))
    a = solve(p)
    print(fmt(a) if a else "OUTSIDE")
