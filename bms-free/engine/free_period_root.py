"""A cofinal family of exact prefix equalities for two rows.

See free-period-root.zh-CN.md. Only integer comparisons are required.
The certificate records one recurrent cut. Use the following copies for the rank equality.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, expand, fmt, parse, validate


class Period(NamedTuple):
    s: int
    b: int
    block: int
    end: int


def lift(p: Row, s: int) -> Row:
    return p[: s - 1] + ((1, 1),) + tuple((max(s, f), g) for f, g in p[s:])


@lru_cache(8192)
def certificate(p: Row) -> Period | None:
    if len(p) < 5 or len(p[0]) != 2:
        return
    a, u = p[-1]
    if u <= 3:
        return
    targets = sorted({g for f, g in p[:-1] if g > 1})
    if len(targets) < 2:
        return
    s, b = targets[-2:]
    if (
        b >= u
        or max(p[s - 1]) > 1
        or any(1 < f < s or g not in (0, 1, s, b) for f, g in p[s:-1])
        or 1 < a < s
    ):
        return

    # At the ordinary low addresses left of b, an instruction through
    # [s,m] reaches s. A weight at a rigid address is always positive.
    m = s
    warm = bool(p[s - 1][1])
    for i, (f, g) in enumerate(p[s : b - 1], s + 1):
        if s <= f <= m:
            m = i
            warm |= g == 1
    first = any(f == 1 for f, g in p[s - 1 : b - 1])
    exit_seen = False
    light = hot = False
    r = b
    pulse = 0
    w = len(p) - u
    q = expand(p, 3)
    for i, (f, g) in enumerate(q[b - 1 :], b):
        if i >= len(p) and (i - u) % w == 0:
            block = (i - u) // w
            before = r
            oldpulse = pulse
            hit = 0
        first |= f == 1
        if s <= f <= m:
            exit_seen = True
            warm |= g == 1
        if i == b or b <= f <= r:
            r = i
            if i > b and (g == b or b < f <= pulse):
                pulse = i
                if i >= len(p) and exit_seen and hot and (warm or light) and first:
                    hit = i
            light |= g == 1
            hot |= g == s
        if i >= len(p) and (i + 1 - u) % w == 0 and hit and before >= u - 1:
            # Two flags say whether the seam reaches an active position
            # and whether it replays a previous local high action.
            trigger = a + (block - 1) * w
            if a < u or (
                (before < trigger or r >= trigger + w)
                and (oldpulse < trigger or pulse >= trigger + w)
            ):
                return Period(s, b, block, hit)


def complete(p: Row) -> Row | None:
    if v := certificate(p):
        q = lift(p, v.s)
        if q != p:
            return q


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    if v := certificate(p):
        print(v)
        print("EQUAL", fmt(lift(p, v.s)))
    else:
        print("OUTSIDE")
