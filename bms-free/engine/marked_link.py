"""Strengthen a parent using evidence from a later column of a marked table.

See marked-link.zh-CN.md.  All coordinates (including the row r) are
1-based.  No nearest-smaller assumption.  All proposed moves are exact.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row, control, chain, relative, covers, expand, validate,
                     parse, matrix_text)
from marked_spans import spans, repeat, highest, fence
from surgery import split_at


def change(p: Row, b: int, r: int, a: int):
    c = p[b-1]
    return p[:b-1]+(c[:r-1]+(a,)+c[r:],)+p[b:]


def first(p: Row, b: int, r: int):
    return next((i for i in range(b+1, len(p)+1) if p[i-1][r-1] == b), 0)


def higher(p: Row, b: int, r: int, a: int):
    """Raising p_r(b) preserves the entire old ancestor chain."""
    old = p[b-1][r-1]
    return (old < a < b and (not old or old in chain(p, a, r-1))
            and (r == 1 or a in chain(p, b, r-2)))


def source(p: Row, b: int, r: int, a: int, y: int, *, tail=True):
    if not b < y <= len(p) or not higher(p, b, r, a):
        return False
    if r > 1 and b not in chain(p, y, r-2):
        return False
    if a not in chain(p, y, r-1):
        return False
    return not tail or all(not v or v in chain(p, y, j)
                           for j, v in enumerate(p[b-1][r:], r))


def marker(p: Row, b: int, r: int, a: int):
    return (b,)*(r-1)+(a,)+p[b-1][r:]


def put(p: Row, i: int, col):
    return p[:i-1]+(col,)+relative(p[i-1:], i, i+1)


def below(p: Row, b: int, r: int, a: int, y: int, z: int):
    return source(p,b,r,a,y) and y < z == first(p,b,r)


def early_check(p: Row, b: int, r: int, a: int, y: int, k: int = 1):
    """Induction on the unmodified table.  Verify its call sites at index k."""
    z = first(p, b, r)
    assert below(p,b,r,a,y,z)
    n = len(p)
    q = change(p,b,r,a)
    validate(q)
    assert covers(p,q,range(1,n+1))
    m = control(p[-1])
    u = p[-1][m-1] if m else n
    if n == z and m == r:
        # Insert an unused marker just after b. Other incoming rows < r
        # go through the old b and may refer to the marker's left context.
        g = marker(p,b,r,a)
        t = put(p,b+1,g)
        validate(t)
        assert highest(p,b) == r
        split = split_at(q,b,r-1)
        assert split is not None and covers(split,t,range(1,len(t)+1))
        assert covers((q[:b]),t[:b+1],(*range(1,b),b+1))
        w = n-b
        big = expand(p,2*k+1)
        small = expand(t,k)
        im = list(range(1,b))
        for i in range(k+1):
            j = i*2*w
            im.extend((b+j,y+j))
            im.extend(range(b+1+j+w,n+j+w))
        assert covers(small,big,im)
        return "paired"
    size = k+int(n == z)
    s = expand(p,size)
    last = k if u < b or (u == b and m <= r) else 0
    for i in range(last,-1,-1):
        shift = i*(n-u)
        addr = a+(shift if a >= u else 0)
        assert below(s,b+shift,r,addr,y+shift,z+shift)
        s = change(s,b+shift,r,addr)
    t = expand(q,k)
    assert s[:len(t)] == t
    return "induct"


def active_check(p: Row, b: int, r: int, a: int, y: int, k: int = 1):
    """Witness may be later than the first use, in its connected component."""
    z = first(p,b,r)
    assert z and source(p,b,r,a,y)
    if y < z:
        return early_check(p,b,r,a,y,k)
    x,l = next((x,l) for x,l in spans(p,b) if x <= z <= l)
    assert y < l
    u = repeat(p,x,y,l)
    g = marker(p,b,r,a)
    t = put(p,x,g)
    validate(t)
    assert covers(t,u,(*range(1,x),y,*range(y+1,len(u)+1)))
    early_check(t,b,r,a,x,k)
    assert covers(change(p,b,r,a),change(t,b,r,a),
                  (*range(1,x),*range(x+1,len(t)+1)))
    return "active"


def shield(p: Row, b: int, r: int, y: int, k: int | None = None):
    """Separate r+1 and strip the suffix above r of the old b."""
    op = fence(p,b,r+1)
    assert op and y < op.l
    if k is not None:
        op.verify(p,k)
    q = op.result
    g = b+1
    assert highest(q,b) == r and highest(q,g) >= r+1
    t = q[:b-1]+(q[b-1][:r]+(0,)*(len(p[0])-r),)+q[b:]
    if control(p[b-1]) > r:
        s = split_at(q,b,r)
        assert s is not None
        assert s == repeat(t,g,g,first(t,g,1))
    return t


class Push(NamedTuple):
    b: int
    r: int
    a: int
    y: int
    kind: str

    def apply(self, p: Row):
        return change(p,self.b,self.r,self.a)

    def verify(self, p: Row, k: int = 1):
        b,r,a,y,kind = self
        q = self.apply(p)
        validate(p)
        validate(q)
        assert covers(p,q,range(1,len(p)+1))
        if kind == 'shield':
            s = shield(p,b,r,y,k)
            t = shield(q,b,r,y,k)
            assert self.apply(s) == t
            return active_check(s,b,r,a,y+1,k)
        return active_check(p,b,r,a,y,k)


def moves(p: Row):
    """Each result strictly increases the lexicographic order at fixed width."""
    h = len(p[0]) if p else 0
    for b in range(2,len(p)-1):
        degree = highest(p,b)
        if not degree:
            continue
        ends = {i:l for x,l in spans(p,b) for i in range(x,l+1)}
        for r in range(1,degree+1):
            z = first(p,b,r)
            guard = (ends[max(i for i in range(b+1,len(p)+1)
                              if p[i-1][r] == b)] if r < degree else 0)
            end = max(guard,ends[z])
            old = p[b-1][r-1]
            if old >= b-1:
                continue
            done = set()
            for y in range(b+1,end):
                for a in chain(p,y,r-1):
                    if a <= old:
                        break
                    if a >= b or a in done or not source(p,b,r,a,y,tail=False):
                        continue
                    if y < ends[z] and source(p,b,r,a,y):
                        kind = 'early' if y < z else 'active'
                    elif y < guard:
                        kind = 'shield'
                    else:
                        continue
                    done.add(a)
                    yield Push(b,r,a,y,kind)


def saturate(p: Row, *, verify=False, trace=False):
    validate(p)
    while True:
        op = next(moves(p),None)
        if op is None:
            return p
        if verify:
            op.verify(p)
        p = op.apply(p)
        if trace:
            print(*op, matrix_text(p))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('columns',nargs='+')
    parser.add_argument('--trace',action='store_true')
    parser.add_argument('--verify',action='store_true')
    args = parser.parse_args()
    p = parse(' '.join(args.columns))
    print(matrix_text(saturate(p, verify=args.verify, trace=args.trace)))
