"""Operations on connected intervals of arbitrary marked parent tables.

All external indices are absolute and start at one.  The optional checks
construct the comparisons for a freely chosen index of the last expansion.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row, control, relative, covers, validate, chain, expand,
                     matrix_text, parse)
from ordinary_separate import split
from partial import components, sub


def spans(p: Row, a: int = 0):
    """First-row components strictly after a, endpoints inclusive."""
    cuts = components(sub(p, a, len(p)))
    return [(a+l+1, a+r) for l, r in zip(cuts, cuts[1:])]


def connected(p: Row, b: int, z: int) -> bool:
    if not 1 <= b <= z <= len(p):
        return False
    v = z
    for i in range(z, b, -1):
        t = p[i-1][0]
        if t >= b:
            v = min(v, t)
        if v >= i:
            return False
    return True


def repeat(p: Row, b: int, e: int, z: int):
    """Insert an additional [b,e] before a connected [b,z]."""
    if not (b <= e < z and connected(p, b, z)):
        raise ValueError("not a proper prefix of a connected interval")
    return p[:e] + relative(p[b-1:], b, e+1)


def bridge(p: Row, b: int, u: int, n: int = 0) -> int:
    """Endpoint in the next block crossing from >=u to [b,u)."""
    v = next(i for i in range(u, len(p)) if b <= p[i-1][0] < u)
    return v + (n+1)*(len(p)-u)


def repeat_check(p: Row, b: int, e: int, z: int, k: int = 1):
    """Verify the one-step proof including all inductive calls at index k."""
    q = repeat(p, b, e, z)
    validate(q)
    n = len(p)
    m = control(p[-1])
    u = p[-1][m-1] if m else n
    left = expand(q, k)
    if z < n and u >= b:
        assert repeat(expand(p, k), b, e, z) == left
    elif u < b:
        r = expand(p, k + int(z == n))
        for i in range(k, -1, -1):
            t = (n-u)*i
            r = repeat(r, b+t, e+t, z+t)
        assert r[:len(left)] == left
    elif m == 1 and u == b:
        r = expand(p, k+1)
        d = n-1-e
        assert covers(left, r, (i + (d if i > e else 0)
                                for i in range(1, len(left)+1)))
    else:
        v = n if m >= 2 else bridge(p, b, u)
        r = repeat(expand(p, k+1), b, e, v)
        assert r[:len(left)] == left
    return True


def highest(p: Row, a: int) -> int:
    return max((r for c in p[a:] for r, v in enumerate(c, 1) if v == a),
               default=0)


class Fence(NamedTuple):
    a: int          # original position
    s: int          # chosen incoming row
    b: int          # last witness to s
    x: int          # start of the relative component containing b
    l: int          # end of the same component
    exception: int  # final control kept at a, or zero
    result: Row

    def verify(self, p: Row, k: int = 1):
        """Check a single reduction of the induction on the shorter side."""
        a, s, b, x, l, keep, q = self
        g = a+1
        n = len(p)
        assert self == fence(p, a, s)
        validate(q)
        assert p[b-1][s-1] == a and connected(p, x, l)
        assert not any(a < y <= l or (y == a and j >= s)
                       for c in p[l:] for j, y in enumerate(c, 1))
        if keep:
            w = l-a
            where = tuple(range(1, a)) + tuple(
                g+i*(w+1)+j for i in range(k+1) for j in range(w))
            assert covers(expand(p[:l], k), expand(q[:l+1], k), where)
        else:
            assert covers(p[:l], q[:l+1],
                          (*range(1, a), *range(g, l+2)))

        m = control(p[-1])
        u = p[-1][m-1] if m else n
        target = expand(q, k)
        if l < n:
            r = expand(p, k)
            count = k+1 if u <= a else 1
            for j in range(count-1, -1, -1):
                op = fence(r, a+(n-u)*j, s)
                assert op and op.s == s
                r = op.result
            assert r == target
        elif u == a and m >= s:
            r = expand(p, k+1)
            im = (*range(1, a+1), *range(n, len(r)+1))
            assert covers(target, r, im)
        elif u > a:
            # Reproduce an additional witness [a]_s *after* all k blocks.
            r = expand(p, k)
            bigger = expand(p, k+1)
            if u <= b:
                w = b+(k+1)*(n-u)
            else:
                t = bridge(p, x, u, k)
                bigger = repeat(bigger, x, len(r), t)
                w = len(r)+1+b-x
            h = len(p[0])
            seed = r+((a,)*s+(0,)*(h-s),)
            assert covers(seed, bigger, (*range(1, len(r)+1), w))
            upper = expand(seed, 1)
            im = (*range(1, a+1), *range(len(r)+1, len(upper)+1))
            assert covers(target, upper, im)
        else:
            # One extra copy supplies the last seam needed in every call.
            assert u < a or keep
            r = expand(p, k+1)
            for j in range(k, -1, -1):
                op = fence(r, a+j*(n-u), s)
                assert op and op.s == s and not op.exception
                r = op.result
            assert r[:len(target)] == target
        return True


def fence(p: Row, a: int, s: int | None = None) -> Fence | None:
    """Give incoming row s a separate target.  Default to the highest."""
    if not 1 <= a < len(p):
        return None
    s = highest(p, a) if s is None else s
    if s < 2 or s > highest(p, a):
        return None
    b = next(i for i in range(len(p), a, -1) if p[i-1][s-1] == a)
    x, l = next((v, w) for v, w in spans(p, a) if v <= b <= w)
    m = control(p[l-1])
    keep = m if 0 < m < s and p[l-1][m-1] == a else 0
    return Fence(a, s, b, x, l, keep, split(p, a, l, s, keep))


def prepare(p: Row, first: int = 3, *, verify: bool = False, k: int = 1):
    """Apply from right to left. Input and result use marked addresses."""
    validate(p)
    if first < 2:
        raise ValueError("least row must be >= 2")
    for a in range(len(p)-1, 0, -1):
        while highest(p, a) >= first:
            op = fence(p, a)
            if verify:
                op.verify(p, k)
            p = op.result
    return p


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("columns", nargs="+")
    parser.add_argument("--first", type=int, default=3)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    print(matrix_text(prepare(parse(" ".join(args.columns)), args.first,
                              verify=args.verify)))
