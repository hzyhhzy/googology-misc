"""Lower bounds from contracting a column followed by a higher controller.

Only the first position may be referenced later. The second column
inherits the low entries of the first or supplies them itself. See
free-contract.zh-CN.md.
"""

from __future__ import annotations
from typing import NamedTuple

from free_bms import Row, parse, fmt, validate, control


class Join(NamedTuple):
    b: int
    m: int
    carry: int

    def valid(self, p: Row):
        b, m, r = self
        if not 1 < b < len(p) or not 1 <= r <= m <= len(p[0]):
            return False
        x, y = p[b - 1 : b + 1]
        if control(y) != m or y[m - 1] >= b or any(x[m - 1 :]):
            return False
        if any(j != b for j in y[: r - 1]):
            return False
        return not any(b + 1 in c or b in c[r:] for c in p[b + 1 :])

    def result(self, p: Row):
        if not self.valid(p):
            raise ValueError("incompatible adjacent controls")
        b, m, r = self
        x, y = p[b - 1 : b + 1]
        c = tuple(x[i] if a == b else a for i, a in enumerate(y))
        return (
            p[: b - 1] + (c,) + tuple(tuple(a - 1 if a > b else a for a in v) for v in p[b + 1 :])
        )


def joins(p: Row):
    if not p or len(p[0]) < 2:
        return
    for b in range(2, len(p)):
        c = p[b]
        m = control(c)
        if m < 2 or c[m - 1] >= b or b not in c[: m - 1]:
            continue
        r = next(i for i, a in enumerate(c, 1) if a != b)
        z = Join(b, m, r)
        if z.valid(p):
            yield z


def candidates(p: Row):
    """Use only deletions for the preliminary lower bound."""
    if not p or len(p[0]) < 2:
        return
    for b in range(2, len(p)):
        c = p[b]
        # Earlier rows can be exposed by dropping higher cells.
        for m in range(2, len(c) + 1):
            if not 0 < c[m - 1] < b or b not in c[: m - 1]:
                continue
            r = next(i for i, a in enumerate(c, 1) if a != b)
            z = Join(b, m, r)
            a = list(p)
            a[b - 1] = p[b - 1][: m - 1] + (0,) * (len(c) - m + 1)
            a[b] = c[:m] + (0,) * (len(c) - m)
            for i in range(b + 1, len(p)):
                a[i] = tuple(
                    0 if t == b + 1 or t == b and j > r else t for j, t in enumerate(p[i], 1)
                )
            yield z.result(tuple(a)), b, m


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:]))
    validate(p)
    for q, b, m in candidates(p):
        print(b, m, fmt(q))
