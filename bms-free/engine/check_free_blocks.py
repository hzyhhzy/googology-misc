"""Cross-check both readers below epsilon_(omega squared)."""

from __future__ import annotations
from collections import Counter
import json
from pathlib import Path
from random import Random
from sys import argv
from free_bms import parse, fmt, tables, turn
from free_epsilon import iterate
from free_blocks import projection, series, border
from free_at_omega import classify, projection as aop, HIGH
from free_omega_towers import (
    ONE,
    OMEGA,
    epsilon,
    Index,
    strict_index,
    evaluate,
    encode,
    decode,
    omega,
    log,
    add,
    approach,
    sup,
    mul_power,
)
from free_frontier import diff
from free_projection import projection as old
from parents import standard
from check_free_finite import physical

rng = Random(763415)
c = Counter()
LIMIT = parse("00 11 20 20")


def known(p, m, b, a):
    g = projection(p, m, b)
    d = a if a < LIMIT else None
    assert g == d, (p, m, b, g, d, a)
    c["known", g is None] += 1


def sample(full):
    data = json.loads(Path(__file__).with_name("free-2x5.json").read_text(encoding="utf8"))
    for j, (key, (z, _)) in enumerate(data.items()):
        if not full and j % 16:
            continue
        p = parse(key)
        low = frozenset(i for i, (f, _) in enumerate(p, 1) if not f)
        known(p, low, 0, parse(z))
        for i in low:
            m = frozenset({i})
            x = old(p, m, complete_small=False)
            if x is None:
                continue
            known(p, m, 0, x)
            b = old(p[:-1], m - {5}, complete_small=False)
            if b is not None:
                known(p, m, 4, diff(b, x))
    print(c, flush=True)


def towers():
    a = encode(epsilon(0))
    count = 0
    for j in range(6):
        b = a
        for k in range(7):
            x = epsilon(Index(j, 0, k))
            assert encode(x) == b and decode(b) == x and standard(b), (x, b, encode(x))
            assert strict_index(x) == Index(j, 0, k + 1)
            b = iterate(b, parse("00"))
            for t in range(1, 6):
                v = {i: 7 + i for i in range(1, t + 1)}
                y = approach(x, t)
                assert y < x and sup(y, t) == x, (x, y, t, sup(y, t))
                assert evaluate(y, v) == evaluate(approach(evaluate(x, v), t), v)
                assert log(omega(y)) == y and omega(log(y)) == y
                assert strict_index(y) <= strict_index(x)
                count += 1
                x = y
        a = iterate(a, parse("00 10"))
    c["tower"] += count


def weighted(p, m, b):
    vac = [i for i, (_, g) in enumerate(p, 1) if not g and not any(i in c for c in p)]
    if not vac:
        return
    w = [ONE] * len(p)
    for i in rng.sample(vac, min(2, len(vac))):
        z = epsilon(Index(rng.randrange(4), 0, rng.randrange(1, 4)))
        w[i - 1] = rng.choice([z, add(z, ONE), add(OMEGA, ONE), OMEGA])
    w = tuple(w)
    q, s, k = physical(p, w, m, b)
    if len(q) > 20:
        return
    y = series(p, w, m, None, 1, b)
    v = projection(q, s, k)
    assert v == (encode(y) if y is not None else None), (p, m, w, b, q, s, k, v, y)
    c["weighted"] += 1


def test(p, m, b):
    n = len(p)
    k = rng.randint(2, 5)
    z = projection(p, m, b, bands=k)
    a = projection(p, m, b)
    assert (a if a is not None and a < encode(border(k)) else None) == z, (p, m, b, a, z, k)
    if z:
        assert z < encode(border(k)) and encode(decode(z)) == z and standard(z), (p, m, b, z, k)
        c["band", strict_index(decode(z)).band] += 1
    if (a := classify(p, m, b)) != HIGH:
        v = aop(p, m, b)
        assert z == v, (p, m, b, z, v, k)
        c["reference"] += 1
    elif z:
        assert z > encode(mul_power(border(1), ONE))
        c["extra"] += 1
    r = rng.randrange(1, k)
    v = projection(p, m, b, bands=r)
    assert (z if z is not None and z < encode(border(r)) else None) == v, (p, m, b, z, v, r, k)
    if not any(p[-1]):
        return
    f, g = p[-1]
    u = g or f
    q = turn(p)
    marks = m | {i + n - u for i in m if u < i < n or i == u and not g}
    if n in m:
        marks |= {len(q)}
    y = projection(q, marks, b, bands=k)
    assert y == z, (p, m, b, q, marks, k, z, y)
    c["turn"] += 1


if __name__ == "__main__":
    full = "--full" in argv
    towers()
    sample(full)
    for j in range(16000 if full else 400):
        n = rng.randint(4, 9)
        p = tuple(
            (
                rng.randrange(i) if rng.randrange(4) else 0,
                rng.randrange(i) if rng.randrange(4) else 0,
            )
            for i in range(1, n + 1)
        )
        m = frozenset(
            i for i, (f, _) in enumerate(p, 1) if not f and rng.randrange(2)
        ) or frozenset({1})
        b = rng.randrange(n) if j % 2 else 0
        try:
            test(p, m, b)
            if not j % 3:
                weighted(p, m, b)
        except Exception:
            print("failure", j, fmt(p), m, b, flush=True)
            raise
        if j % 2000 == 1999:
            print(j + 1, c, flush=True)
    print("OK", c)
