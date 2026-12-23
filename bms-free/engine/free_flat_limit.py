"""Two-row limits with a second high target in low-isolated intervals.

See free-flat-limit.zh-CN.md for the strict bound on *all* expansion terms.
"""

from __future__ import annotations
from typing import NamedTuple

from free_bms import Row, fmt, parse, validate
from free_surround import gate, finish


class Bound(NamedTuple):
    root: int
    blocks: tuple[tuple[int, int], ...]

    def upper(self, p: Row) -> Row:
        b = self.root
        return p[: b - 1] + ((1, 1),) + tuple((f or 1, g) for f, g in p[b:])


def lower(p: Row) -> Row:
    """Keep the prefix before the final cut, delete interfering edges."""
    u = p[-1][1]
    return (
        p[: u - 1]
        + tuple((f if f == 1 or f >= u else 0, g if g == 1 else 0) for f, g in p[u - 1 : -1])
        + p[-1:]
    )


def cover(p: Row, b: int):
    """Find the least interval for each return, with no interior low entry."""
    u = p[-1][1]
    if not 1 < b < u or max(p[b - 1]) > 1 or p[u - 1][1] > 1:
        return
    if any(1 < f < b or g not in (0, 1, b) for f, g in p[b:-1]):
        return
    blocks = []
    for j, (_, g) in enumerate(p[b:-1], b + 1):
        if g != b:
            continue
        # Close to the left under low targets, to the right under low sources.
        a = c = j
        while True:
            t = min((f for f, _ in p[a - 1 : c] if f > 1), default=a)
            if t < a:
                a = t
                if a <= b or a <= u <= c:
                    return
                continue
            i = max((k for k, (f, _) in enumerate(p[c:], c + 1) if a < f <= c), default=c)
            if i == c:
                break
            c = i
            if c == len(p) or a <= u <= c:
                return
        blocks.append((a, c))
    return Bound(b, tuple(blocks))


def witness(p: Row):
    if len(p) < 4 or len(p[0]) != 2:
        return
    f, u = p[-1]
    if not f >= u > 2:
        return
    b = max(g for _, g in p[:-1])
    if 1 < b < u and (v := cover(p, b)) and gate(lower(p), u, len(p)):
        return v


def solve(p: Row, read=None):
    if v := witness(p):
        a = p[: v.root - 1]
        if len(a) == 1:
            return finish(p, a, a)
        if read and (z := read(a)):
            return finish(p, *z)


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    if v := witness(p):
        print("root", v.root, "blocks", v.blocks)
        print("lower", fmt(lower(p)))
        print("upper", fmt(v.upper(p)))
        from free_solver import normalize, simple_red

        def read(a):
            if z := normalize(a, budget=0):
                return z.answer, simple_red(a, z.answer)

        if z := solve(p, read):
            print("N", fmt(z[0]))
            print("X", fmt(z[1]))
    else:
        print("OUTSIDE")
