"""Check the two comparisons independently, then replay their combination."""

from collections import Counter
from random import Random
import sys
from unittest.mock import patch

from free_bms import validate, expand, control, tables, parse
from free_double_return import upper, Twice, certificate, solve
from free_solver import normalize, simple_red


def compare(p, q, kind, d):
    if q is None:
        return
    validate(q)
    d[kind] += 1
    x = normalize(p, budget=0)
    y = normalize(q, budget=0)
    if not x or not y:
        return
    if kind == "upper":
        assert x.answer <= y.answer, (p, q, x, y)
        d["rank"] += 1
        d["strict"] += x.answer < y.answer
    else:
        u = simple_red(p, x.answer)
        v = simple_red(q, y.answer)
        if u and v:
            assert v <= u, (p, q, u, v)
            d["red"] += 1
            d["smaller"] += v < u


def check(p, d):
    c = certificate(p)
    if not c:
        return
    d["pair"] += 1
    d["second"] += bool(c.repeat)
    for q in (c.p, c.lo, c.hi):
        validate(q)
    if not (n := solve(p)):
        return
    d["solved"] += 1
    if old := normalize(p, budget=0):
        assert n == old.answer, (p, c, old, n)
        d["known"] += 1
    for k in range(3) if control(p[-1]) else range(1):
        t = expand(p, k)
        if len(t) <= 11 and (old := normalize(t, budget=0)):
            assert old.answer < n, (p, c, t, old, n)
            d["term"] += 1


def sample(z):
    a = z.randrange(2, 5)
    p = [(z.randrange(i), z.randrange(i)) for i in range(1, a)]
    p.append((z.randrange(a), 0))
    n = z.randrange(0, 4)
    if z.randrange(2):
        for i in range(1 + z.randrange(3)):
            p.append(
                (z.choice([0, 1, *range(a + 1, len(p) + 1)]), z.choice([0, *range(a, len(p) + 1)]))
            )
        kind = "upper"
    else:
        p.extend(((1, 0), (a, 1), (a, 1)))
        kind = "lower"
    b = len(p)
    for j in range(n):
        t = [*range(a + 1), *range(b + 1, len(p) + 1)]
        p.append((z.choice(t), z.choice(t)))
    p = tuple(p)
    validate(p)
    q = upper(p, a, b) if kind == "upper" else Twice(a).lower(p)
    return p, q, kind


def main(full):
    d = Counter()
    for n in (5, 6) if full else (5,):
        for p in tables(2, n):
            if p[1][1] == 0 and (2, 1) in p[3:-1]:
                check(p, d)
            if (1, 0) in p and p.count((2, 1)) > 1:
                compare(p, Twice(2).lower(p), "lower", d)
        print(n, d, flush=True)
    for s in ("00", "10"):
        p = parse(f"00 {s} 12 33 21 04")
        assert solve(p) == parse("00 11 22 21 44 40 60")
        check(p, d)
    z = Random(542158)
    for i in range(4000 if full else 120):
        compare(*sample(z), d)
        if i % 1000 == 999:
            print(i + 1, d, flush=True)
    for i in range(2500 if full else 100):
        p = [(0, 0), (z.randrange(2), 0), (1, z.choice((0, 2))), (2, 1)]
        if z.randrange(2):
            p.append((2, 1))
        for _ in range(1 + z.randrange(4)):
            t = [0, 1, 2, *range(6, len(p) + 1)]
            p.append((z.choice(t), z.choice(t)))
        check(tuple(p), d)
    print("OK", d)


if __name__ == "__main__":
    with patch("free_double_return.solve", return_value=None):
        main("--full" in sys.argv)
