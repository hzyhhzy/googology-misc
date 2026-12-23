"""Apply an isolated-interval upper bound at a row below the top.

A caller may itself receive higher pointers. Its overwritten copies
can then be shorter than their counterparts in the larger table.
"""

from __future__ import annotations

from dataclasses import dataclass

from free_bms import Row, fmt, parse, validate


@dataclass(frozen=True)
class UpperBox:
    p: Row
    a: int
    b: int
    r: int

    def valid(self, *, witness=True) -> bool:
        a, b, r = self.a, self.b, self.r
        if not 1 <= a <= b <= len(self.p) or not 1 <= r <= len(self.p[0]):
            return False
        active = False
        for c in self.p[b:]:
            for i, t in enumerate(c, 1):
                if not a <= t <= b:
                    continue
                if t != a or i != r or any(c[r:]):
                    return False
                active = True
        return active or not witness

    def exposed(self) -> bool:
        """True when some designated position has a higher incoming edge."""
        sites = {i for i, c in enumerate(self.p, 1) if i > self.b and c[self.r - 1] == self.a}
        return any(v in sites for c in self.p for v in c[self.r :])

    def run(self, *, witness=True) -> tuple[Row, tuple[int, ...]]:
        if not self.valid(witness=witness):
            raise ValueError(
                "all incoming edges must be highest in their columns, in one row, into the start"
            )
        p, a, b, r = self.p, self.a, self.b, self.r
        h = len(p[0])
        out = list(p[:b]) + [(0,) * h]
        first = list(range(b + 1))
        for c in p[b:]:
            i = len(out) + 1
            z = tuple(first[x] for x in c)
            first.append(i)
            if c[r - 1] != a:
                out.append(z)
                continue
            out.append(z[: r - 1] + p[a - 1][r - 1 :])
            out.extend(tuple(x + i - a if x >= a else x for x in w) for w in p[a:b])
            out.append((b + 1,) + (0,) * (h - 1))
        first.append(len(out) + 1)
        return tuple(out), tuple(first)

    def result(self):
        return self.run()[0]


def boxes(p: Row, *, include_top=False):
    if not p:
        return
    for b in range(1, len(p)):
        a = max((x for c in p[b:] for x in c if x <= b), default=0)
        if not a:
            continue
        for r in range(1, len(p[0]) + int(include_top)):
            z = UpperBox(p, a, b, r)
            if z.valid():
                yield z


@dataclass(frozen=True)
class Window:
    """A prefix box with later references to its first column.

    With no overwriting of the inherited cells, use the box unchanged.
    Otherwise, unexposed boxes give a lower bound by clearing these cells.
    """

    p: Row
    a: int
    b: int
    r: int
    j: int
    stop: int

    def prefix(self) -> UpperBox:
        return UpperBox(self.p[: self.j], self.a, self.b, self.r)

    def valid(self) -> bool:
        if not self.b < self.j <= len(self.p) or not self.prefix().valid():
            return False
        if not self.r <= self.stop <= len(self.p[0]):
            return False
        for c in self.p[self.j :]:
            if any(self.a < v <= self.j for v in c) or self.a in c[self.stop :]:
                return False
        return self.r == self.stop or not self.prefix().exposed()

    def relation(self) -> str:
        if self.stop > self.r:
            return "lower"
        return "upper" if self.prefix().exposed() else "equal"

    def result(self) -> Row:
        if not self.valid():
            raise ValueError("invalid window or an exposed lower-bound substitution")
        q, index = self.prefix().run()
        if self.stop > self.r:
            out = list(q)
            for i in range(self.b + 1, self.j + 1):
                if self.p[i - 1][self.r - 1] == self.a:
                    t = index[i] - 1
                    v = out[t]
                    out[t] = v[: self.r - 1] + (0,) * (self.stop - self.r) + v[self.stop - 1 :]
            q = tuple(out)
        delta = len(q) - self.j
        return q + tuple(tuple(x + delta if x > self.j else x for x in c) for c in self.p[self.j :])


def windows(p: Row):
    """Non-top cases for which the suffix actually points at a."""
    for j in range(2, len(p)):
        a = max((x for c in p[j:] for x in c if x <= j), default=0)
        if not 0 < a < j:
            continue
        stop = max(r for c in p[j:] for r, x in enumerate(c, 1) if x == a)
        for z in boxes(p[:j]):
            if z.a == a and (stop <= z.r or not z.exposed()):
                yield Window(p, a, z.b, z.r, j, max(stop, z.r))


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    for z in boxes(p):
        print(z.a, z.b, z.r, "upper" if z.exposed() else "equal", fmt(z.result()))
    for w in windows(p):
        print("through", w.j, w.a, w.b, w.r, w.relation(), fmt(w.result()))
