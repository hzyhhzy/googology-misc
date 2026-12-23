"""Check the relative word limit independently at three concrete bases."""

from collections import Counter
from random import Random
from unittest.mock import patch
import sys

from arithmetic import next_epsilon
from parents import diagonal, standard
from free_bms import tables, expand, fmt, validate
import free_flat_replay as replay
from free_fan import o
import free_open
from free_open_high import specialize
from free_dual import state
from free_solver import normalize
from check_free_flat_limit import start

compute = replay.solve
bases = (replay.BASE, next_epsilon(replay.BASE), diagonal(2, 3))


def check(p, d, deep=True):
    w = replay.replay(p)
    if not w:
        return
    d["trigger"] += 1
    t = compute(p, start)
    if not t:
        return
    n, x = t
    b, a = replay.index(p)
    assert b == w.root
    assert standard(n) and standard(x) and x <= n
    d["solved"] += 1
    d["extra-prefix"] += b > 2
    d["marked-only"] += not all(f for f, g in p[b - 1 :])
    d["indirect"] += p[-1][0] > p[-1][1]
    if not deep:
        return
    if v := normalize(p, budget=0):
        assert v.answer == n, (fmt(p), v, fmt(n))
        d["old"] += 1
    if p[-1][0] == p[-1][1] and all(p[-1][1] not in c for c in p[p[-1][1] : -1]):
        m = len(p)
        q = p[:-1] + ((p[-1][1], 0), (m, m))
        if v := normalize(q, budget=0):
            assert v.answer == n, (p, q, n, v)
            d["two-columns"] += 1
    z = w.upper(p)
    for r in bases:
        total = o.encode(specialize(a, o.read_standard(r)))
        assert total == replay.opened(p, b, r) == replay.opened(p, b, r, True)
        d["base"] += 1
        old = None
        for k in (0, 1, 2):
            target = expand(z, k)
            c = free_open.sector(target, b)
            assert c and free_open.inactive(c)
            value = free_open.formal(c, r).n
            assert (not old or old < value) and value < total, (p, k, r, value, total)
            old = value
            d["opened"] += 1
    if b == 2:
        old = None
        for k in (0, 1, 2):
            q = expand(p, k)
            if len(q) > 13:
                break
            v = state(q)
            assert (not old or old < v.n) and v.n < n and v.x < x, (p, v, t)
            old = v.n
            d["actual"] += 1


def make(r):
    b = r.randint(2, 5)
    p = [(r.randrange(j), r.randrange(min(j, 3))) for j in range(1, b)]
    p.append((r.randrange(2), 1))
    if r.randrange(3) == 0:
        p.append((1, b))
    u = len(p) + 1
    p.append((r.choice([1, b]), 0))
    for j in range(r.randrange(1, 4)):
        f = len(p) + 1
        p.append((r.randrange(2), r.choice([0, 1, b])))
        p.append((f, b))
        if r.randrange(2):
            p.append((r.choice([u, f]), 0))
    f = u
    for j in range(r.randrange(3)):
        p.append((f, 0))
        f = len(p)
    p.append((f, u))
    validate(tuple(p))
    return tuple(p)


def main(full):
    d = Counter()
    for width in range(4, 7 if full else 6):
        for p in tables(2, width):
            check(p, d)
        print(width, d, flush=True)
    rng = Random(821)
    for i in range(1200 if full else 90):
        p = make(rng)
        check(p, d, i % 5 == 0 and len(p) <= 11)
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    with patch("free_flat_replay.solve", new=lambda *args: None):
        main("--full" in sys.argv)
