"""Independent tests of closing a pair into one column."""

from collections import Counter
from random import Random
import sys
from free_bms import expand, control, tables, validate
from free_contract import joins, Join, candidates
from free_guard import covers
from free_solver import normalize
from check_free_box import direct


def terminal(p, z, k, d):
    b, m, r = z
    q = z.result(p)
    a = p[-1][m - 1]
    x, y = expand(p, k), expand(q, k)
    # Erase the rows pointing into the extra column from high to low.
    w = b + 1 - a
    starts = {b + j * w for j in range(k + 1)}
    for s in range(m - 2, -1, -1):
        v = []
        for i, c in enumerate(x):
            if c[s] not in starts:
                v.append(c)
                continue
            t = c[s]
            assert i == t and not any(t in e[s + 1 :] for e in x)
            v.append(c[:s] + (x[t - 1][s],) + c[s + 1 :])
            d["bypass"] += 1
        if tuple(v) != x and len(p) <= 5 and k <= 2:
            assert covers(tuple(v), x)
            d["guard"] += 1
        x = tuple(v)
    addr = [j for j in range(len(x) + 1) if j not in starts]
    direct(y, x, addr)
    assert len(addr) == len(y) + 1
    d["terminal"] += 1


def check(p, z, k, d):
    b, m, r = z
    assert z.valid(p)
    if b + 1 == len(p):
        terminal(p, z, k, d)
        return
    v = control(p[-1])
    u = p[-1][v - 1] if v else len(p)
    assert u != b + 1
    x = expand(p, k)
    copies = k if u <= b else 0
    for j in range(copies, -1, -1):
        z1 = Join(b + j * (len(p) - u), m, r)
        assert z1.valid(x), (p, z, k, j, x)
        x = z1.result(x)
    y = expand(z.result(p), k)
    assert x == y, (p, z, k, x, y)
    if u == b and k:
        d["seam"] += 1
    if copies:
        d["many"] += 1
    d["context"] += 1


def random_case(rng):
    n = rng.randint(3, 11)
    h = rng.randint(2, 6)
    b = rng.randint(2, n - 1)
    m = rng.randint(2, h)
    r = rng.randint(1, m)
    p = [tuple(rng.randrange(j) for _ in range(h)) for j in range(1, b + 1)]
    p[-1] = p[-1][: m - 1] + (0,) * (h - m + 1)
    t = rng.randrange(1, b)
    p.append(
        (b,) * (r - 1) + tuple(rng.randrange(b + 1) for _ in range(m - r)) + (t,) + (0,) * (h - m)
    )
    for j in range(b + 2, n + 1):
        p.append(
            tuple(
                rng.choice([u for u in range(j) if u != b + 1 and (u != b or i < r)])
                for i in range(h)
            )
        )
    return tuple(p), Join(b, m, r)


def run(full):
    d = Counter()
    for h, n in [(2, 4), (3, 3), (2, 5), (3, 4), (4, 3)] if full else [(2, 4), (3, 3)]:
        for p in tables(h, n):
            for z in joins(p):
                d["valid"] += 1
                validate(z.result(p))
                for k in range(3):
                    check(p, z, k, d)
            for q, b, m in candidates(p):
                d["lower"] += 1
                if (v := normalize(q, budget=0)) and (w := normalize(p, budget=0)):
                    assert v.answer <= w.answer, (p, q, v, w)
                    d["checked"] += 1
                    if v.answer != w.answer:
                        d["strict"] += 1
        print(h, n, d, flush=True)
    rng = Random(174220)
    for i in range(28000 if full else 1200):
        p, z = random_case(rng)
        check(p, z, rng.randrange(6), d)
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    run("--full" in sys.argv)
