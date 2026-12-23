"""Lower bounds from one copied interval, with a Lean-checked squeeze."""

from __future__ import annotations
from typing import NamedTuple
from pathlib import Path
import json
import sys
from itertools import chain
from free_bms import Row, fmt, parse, validate
from free_return import Map, accept
from free_envelope import floor, ceiling
from free_deferred import solve as delayed, witness
from free_solver import marked_nf


class Certificate(NamedTuple):
    p: Row
    a: Row
    source: Row
    mapping: Map
    answer: Row

    def wire(self):
        return (
            self.p,
            (
                self.a,
                (
                    self.source,
                    (self.mapping.image, (self.mapping.level, tuple(range(len(self.source) + 1)))),
                ),
            ),
        )

    def verify(self):
        sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
        try:
            import build
        finally:
            sys.path.pop(0)
        (v,) = build.run("ReturnNormProbe", json.dumps(self.wire()) + "\n")
        if json.loads(v) != [list(c) for c in self.answer]:
            raise RuntimeError("the Lean result differs from the proposed normal form")
        return self.answer


def stretch(p: Row, j: int, d: int, length: int | None = None) -> tuple[Row, Map]:
    """Replace one active edge by its internal subinterval, deleting higher users."""
    t = p[j - 1][d - 1]
    assert 0 < t < j
    if length is None:
        length = j - t
    assert 1 < length <= j - t
    r = length - 1
    h = len(p[0])
    q = p[: j - 1] + (p[j - 1][: d - 1] + (0,) * (h - d + 1),)
    q += tuple(tuple((x + j - t) if x >= t else 0 for x in c) for c in p[t : t + r])
    q += tuple(
        tuple((x + r) if x > j else 0 if x == j and s > d else x for s, x in enumerate(c, 1))
        for c in p[j:]
    )
    cert = Map(
        tuple(range(j)) + (j,) * length + tuple(range(j + 1, len(p) + 1)),
        (0,) * j + (d,) + (0,) * (len(q) - j),
    )
    assert accept(q, p, cert)
    return q, cert


def stretches(p: Row):
    for j, c in enumerate(p, 1):
        for d, t in enumerate(c, 1):
            if 0 < t < j - 1:
                yield stretch(p, j, d)


def search(p: Row, *, only_new=False) -> Certificate | None:
    validate(p)
    c = ceiling(p)
    goal = marked_nf(c)
    for q, w in chain([(p, Map(tuple(range(len(p) + 1)), (0,) * (len(p) + 1)))], stretches(p)):
        lower = delayed(q) or floor(q)
        if marked_nf(lower) == goal:
            if only_new and q == p:
                return None
            assert witness(lower, q) is not None
            assert accept(q, p, w)
            return Certificate(p, q, lower, w, goal)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--lean", action="store_true")
    opt = cli.parse_args()
    p = parse(" ".join(opt.columns))
    cert = search(p)
    if cert:
        print("bound", fmt(cert.source))
        print("intermediate", fmt(cert.a))
        print("image", *cert.mapping.image[1:])
        print("levels", *cert.mapping.level[1:])
        print("answer", fmt(cert.verify() if opt.lean else cert.answer))
    else:
        print("UNKNOWN")
