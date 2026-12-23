"""Check the epsilon grading, the capped reader, and symbolic cofinal towers."""

from __future__ import annotations
import json
from collections import Counter
from pathlib import Path
from random import Random
from sys import argv
from math import inf
from free_bms import parse, fmt, turn, tables
from parents import standard
from free_decide import compare_projection
from free_projection import projection as previous
from free_frontier import diff
from free_grade import grade, projection, regular, Grade, HIGH, series as classify
from free_finite import projection as below, series
from free_omega_towers import (
    ONE,
    OMEGA,
    epsilon,
    encode,
    decode,
    omega,
    add,
    approach,
    sup,
    evaluate,
    log,
)

rng = Random(7204752)
c = Counter()
LIMIT = parse("00 11 20")


def expected(a):
    if a >= LIMIT:
        return HIGH
    i = 0
    while True:
        z = encode(epsilon(i))
        if a == z:
            return Grade(i + 1, i)
        if a < z:
            return regular(i)
        i += 1


def check(p, m, b, a):
    g = grade(p, m, b)
    assert g == expected(a), (p, m, b, g, fmt(a))
    if g != HIGH:
        q = projection(p, m, b)
        assert q == a, (p, m, b, g, q, a)
        assert encode(decode(q)) == q
    c["known", g] += 1


def known(full):
    data = json.loads(Path(__file__).with_name("free-2x5.json").read_text(encoding="utf8"))
    for j, (key, (z, _)) in enumerate(data.items()):
        if not full and j % 15:
            continue
        p = parse(key)
        low = frozenset(i for i, (f, g) in enumerate(p, 1) if not f)
        check(p, low, 0, parse(z))
        for i in low:
            m = frozenset({i})
            x = previous(p, m, complete_small=False)
            if x is None:
                continue
            check(p, m, 0, x)
            a = previous(p[:-1], m - {len(p)}, complete_small=False)
            if a is not None:
                check(p, m, len(p) - 1, diff(a, x))
    print("old", c, flush=True)


def physical(p, w, m, b):
    addr = [0]
    q = []
    k = 0
    marked = set()
    for i, ((f, g), v) in enumerate(zip(p, w), 1):
        prev = len(q)
        addr.append(prev + 1)
        if v == ONE:
            q.append((addr[f], addr[g]))
            if i in m:
                marked.add(prev + 1)
        else:
            assert not g and not any(i in x for x in p)
            for a, d in encode(v):
                q.append((a + prev if a else addr[f], d + prev if d else 0))
                if not a and i in m:
                    marked.add(len(q))
        if i == b:
            k = len(q)
    return tuple(q), frozenset(marked), k


def test(p, m, b):
    n = len(p)
    g = grade(p, m, b)
    assert g.compare(0) == compare_projection(p, m, b), (p, m, b, g)
    cap = rng.randint(0, 5)
    z = below(p, m, b, index=cap)
    assert (g.strict > cap) == (z is None), (p, m, b, g, z, cap)
    if g != HIGH:
        y = projection(p, m, b)
        assert y is not None and (not y or standard(y)) and expected(y) == g, (p, m, b, g, y)
        if z is not None:
            assert z == y
    c["random", g == HIGH] += 1
    if any(p[-1]):
        f, h = p[-1]
        u = h or f
        q = turn(p)
        mark = m | {i + n - u for i in m if u < i < n or i == u and not h}
        if n in m:
            mark |= {len(q)}
        assert grade(q, mark, b) == g, (p, m, b, q, mark, g, grade(q, mark, b))
        if g != HIGH:
            assert projection(q, mark, b) == y, (p, m, b, q, mark, g, y, projection(q, mark, b))
        c["turn"] += 1

    vac = [i for i, (_, h) in enumerate(p, 1) if not h and not any(i in x for x in p)]
    if not vac:
        return
    w = [ONE] * n
    a = [0] * n
    for i in rng.sample(vac, min(len(vac), 2)):
        a[i - 1] = rng.randint(0, 4)
        w[i - 1] = add(epsilon(a[i - 1] - 1) if a[i - 1] else OMEGA, ONE)
    q, s, k = physical(p, w, m, b)
    e = classify(p, tuple(a), m, b)
    assert grade(q, s, k) == e, (p, a, m, b, q, s, k, e, grade(q, s, k))
    cap = max(cap, max(a))
    z = series(p, tuple(w), m, cap, 1, b)
    r = below(q, s, k, index=cap)
    assert (z is None) == (e.strict > cap), (p, a, m, b, e, cap, z)
    assert r == (encode(z) if z is not None else None), (p, a, m, b, q, s, k, e, cap, r, z)
    c["weight"] += 1


def randoms(count):
    for j in range(count):
        n = rng.randint(3, 10)
        p = tuple(
            (
                rng.randrange(i) if rng.randrange(3) else 0,
                rng.randrange(i) if rng.randrange(4) else 0,
            )
            for i in range(1, n + 1)
        )
        m = frozenset(
            i for i, (f, g) in enumerate(p, 1) if not f and rng.randrange(2)
        ) or frozenset({1})
        b = rng.randrange(n)
        try:
            test(p, m, b)
        except Exception:
            print("failed at", j, fmt(p), m, b, flush=True)
            raise
        if j % 2000 == 1999:
            print("random", j + 1, c, flush=True)


def towers():
    for i in range(5):
        a = epsilon(i)
        for j in range(1, 6):
            u = approach(a, j)
            assert u < a and sup(u, j) == a
            assert omega(log(u)) == u
            v = {k: 4 + k for k in range(1, j + 1)}
            assert evaluate(u, v) == evaluate(approach(evaluate(a, v), j), v)
            a = u
            c["tower"] += 1


if __name__ == "__main__":
    full = "--full" in argv
    towers()
    known(full)
    randoms(16000 if full else 300)
    print("OK", c)
