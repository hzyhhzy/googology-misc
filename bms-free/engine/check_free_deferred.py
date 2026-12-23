"""Check the delayed comparison, its translated embeddings and its normal forms."""

from __future__ import annotations
import sys
from collections import Counter
from random import Random
from free_bms import control, expand, marked, parse, tables
from free_deferred import reaches, solve, witness
from free_envelope import floor
from free_bounds import ancestor, closure
from free_solver import marked_nf, normalize

stats = Counter()


def exercise(s, p, f=None, kmax=2):
    if not s:
        return
    if f is None:
        f = tuple(range(len(s) + 1))
    cert = witness(s, p, f)
    assert cert is not None, (s, p, f)
    if cert:
        stats["delayed"] += 1
    elif any(t and not ancestor(p, f[i], 0, f[t]) for i, (t, *_) in enumerate(s, 1)):
        stats["bypass"] += 1
    else:
        stats["ordinary"] += 1
    if f[-1] != len(p):
        p = p[: f[-1]]
    m = control(s[-1])
    n = len(s)
    if not m:
        assert witness(s[:-1], p[:-1], f[:-1]) is not None
        return
    u = s[-1][m - 1]
    v = f[u]
    m0 = control(p[-1])
    assert m0 >= m
    if m >= 2:
        assert ancestor(p, len(p), m - 1, v)
    else:
        assert reaches(p, p[-1][0], v, len(p))
    q = p[:-1] + (p[-1][: m - 1] + (v,) + (0,) * (len(p[0]) - m),)
    assert witness(s, q, f) is not None
    for k in range(kmax + 1):
        d = int(m > 1)
        a = expand(s, k)
        b = expand(q, k + d)

        def image(i):
            if i < u:
                return f[i]
            j, t = divmod(i - u, n - u)
            return f[t + u] + (j + d) * (len(p) - v)

        g = tuple(image(i) for i in range(len(a) + 1))
        assert witness(a, b, g) is not None, (s, p, f, cert, k, a, b, g)
        stats["terms"] += 1
        if cert and g[-1] != len(b):
            stats["nonfinal"] += 1


def slow(p, q, a, z):
    todo = {q}
    while todo:
        x = todo.pop()
        if x == a:
            return True
        todo.update(t for j in range(x, z) if a <= (t := p[j - 1][0]) < x)
    return False


def exhaustive(h, n, full):
    for p in tables(h, n):
        if n < 6:
            for z in range(2, n + 1):
                for a in range(1, z):
                    for q in range(a, z):
                        assert reaches(p, q, a, z) == slow(p, q, a, z)
                        stats["reach"] += 1
        if marked(p):
            continue
        s = solve(p)
        if s:
            assert s == closure(p)
            exercise(s, p, kmax=4)
            new = marked_nf(s)
            old = marked_nf(floor(p))
            assert old <= new
            stats["equal"] += 1
            if old < new:
                stats["beyond-floor"] += 1
            if n < 6 or (full and stats["equal"] % 8 == 0):
                r = normalize(p, budget=0)
                if r and "deferred-low" not in r.proof:
                    assert new == r.answer, (s, p, r)
                    stats["confirmed"] += 1
        if n < 5:
            a = floor(p)
            for i, c in enumerate(p):
                for u in range(1, i + 1):
                    if u == c[0]:
                        continue
                    cand = a[:i] + ((u,) + a[i][1:],) + a[i + 1 :]
                    if witness(cand, p) is not None:
                        exercise(cand, p, kmax=2)
    print(h, n, stats, flush=True)


def sample(rng):
    n, h = rng.randrange(3, 11), rng.randrange(2, 8)
    s = closure(tuple(tuple(rng.randrange(i) for _ in range(h)) for i in range(1, n + 1)))
    # Insert a column on either side of each chosen image. A delayed edge
    # gets a later low release. A bypass may use a different earlier one.
    f = [0]
    p = []
    from free_deferred import last_cuts

    end = last_cuts(s)
    for i, c in enumerate(s, 1):
        a = f[c[0]]
        typ = rng.randrange(3) if a else 0
        if typ == 1 and end[i] == i:
            typ = 2

        def add(v):
            p.append((v,) + tuple(rng.randrange(len(p) + 1) for _ in range(1, h)))

        if rng.randrange(2):
            add(rng.randrange(len(p) + 1))
        if typ == 2:
            add(0)
            q = len(p)
            add(a)
        f.append(len(p) + 1)
        p.append((0 if typ == 1 else q if typ == 2 else a,) + tuple(f[t] for t in c[1:]))
        if typ == 1:
            add(a)
    return s, tuple(p), tuple(f)


def main(full):
    from unittest.mock import patch

    # Independent comparison when the new solver is disabled.
    with patch("free_solver.free_deferred.solve", return_value=None):
        for h, n in [(2, 4), (3, 3), (4, 3), (3, 4), (2, 5)] + ([(2, 6)] if full else []):
            exhaustive(h, n, full)
        for inp in ["00 10 01 22 33 55", "00 10 01 33 22 44"]:
            p = parse(inp)
            s = solve(p)
            assert marked_nf(s) == parse("00 11 22 33")
            exercise(s, p, kmax=10)
            for k in range(5):
                t = normalize(expand(p, k), budget=0)
                if t:
                    assert t.answer < marked_nf(s)
                    stats["terms-ranked"] += 1
    rng = Random(3476271)
    for _ in range(12000 if full else 1000):
        s, p, f = sample(rng)
        exercise(s, p, f, kmax=3)
    print("OK", stats)


if __name__ == "__main__":
    main("--full" in sys.argv)
