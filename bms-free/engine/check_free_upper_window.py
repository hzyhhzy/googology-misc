"""Verify arbitrary-row windows, including overwrites of the window head."""

from collections import Counter
from random import Random
import sys

from free_bms import tables, expand, control, validate
import free_upper_box as boxes
from free_upper_box import Window
from free_solver import normalize
from check_free_upper_box import random_box


def check(w, d, rank):
    assert w.valid()
    p = w.p
    a, b, r, j, stop = w.a, w.b, w.r, w.j, w.stop
    q = w.result()
    validate(q)
    kind = w.relation()
    d[kind] += 1
    if rank:
        if (x := normalize(p, budget=0)) and (y := normalize(q, budget=0)):
            if kind != "lower":
                assert x.answer <= y.answer, (w, x, y)
            if kind != "upper":
                assert y.answer <= x.answer, (w, x, y)
            d["checked"] += 1
            if x.answer != y.answer:
                d["strict-" + kind] += 1
    m = control(p[-1])
    u = p[-1][m - 1] if m else len(p)
    for k in range(4):
        v = expand(p, k)
        for i in range(k if u <= a else 0, -1, -1):
            off = (len(p) - u) * i
            s = Window(v, a + off, b + off, r, j + off, stop)
            assert s.valid(), (w, k, i, s)
            assert s.relation() == kind, (w, k, i, s)
            v = s.result()
        assert v == expand(q, k), (p, w, k, v, q)
        if u == a and m > r and k:
            d["reset"] += 1
        d["terms"] += 1


def sample(rng):
    z = random_box(rng)
    p = z.p
    j = len(p)
    for i in range(j + 1, j + 1 + rng.randint(1, 5)):
        h = len(p[0])
        places = list(range(z.a + 1)) + list(range(j + 1, i))
        c = [rng.choice(places) for _ in range(h)]
        if z.exposed():
            for k in range(z.r, h):
                if c[k] == z.a:
                    c[k] = 0
        if i == j + 1 or not rng.randrange(3):
            c[rng.randrange(z.r if z.exposed() else h)] = z.a
        p += (tuple(c),)
    stop = max([z.r] + [t for c in p[j:] for t, x in enumerate(c, 1) if x == z.a])
    return Window(p, z.a, z.b, z.r, j, stop)


def main(full):
    d = Counter()
    for h, n in [(2, 5), (3, 4), (4, 3), (3, 3)] if full else [(2, 4), (3, 3)]:
        for p in tables(h, n):
            found = list(boxes.windows(p))
            slow = []
            for j in range(2, n):
                for z in boxes.boxes(p[:j]):
                    later = [i for c in p[j:] for i, x in enumerate(c, 1) if x == z.a]
                    if later:
                        w = Window(p, z.a, z.b, z.r, j, max(z.r, max(later)))
                        if w.valid():
                            slow.append(w)
            assert found == slow
            for w in found:
                check(w, d, h == 2 or len(w.result()) < 7)
        print(h, n, d, flush=True)
    rng = Random(201776)
    for i in range(16000 if full else 1000):
        w = sample(rng)
        check(w, d, False)
        d["random"] += 1
    print("OK", d)


if __name__ == "__main__":
    main("--full" in sys.argv)
