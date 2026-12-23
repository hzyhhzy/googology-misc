"""Stretch all columns by the same positive row multiplicities.

The reachability result works even for marked addresses. Normalization
does not in general commute with stretching. See ordinary-stretch.zh-CN.md.
"""
from __future__ import annotations
from collections import Counter
from functools import lru_cache
from itertools import groupby
from parents import Row, compressed_path, control, expand, replay_compressed


def stretch(p: Row, multiplicities) -> Row:
    m=tuple(multiplicities)
    if p and len(p[0])!=len(m) or any(type(t)!=int or t<1 for t in m):
        raise ValueError("one positive multiplicity per row required")
    return tuple(tuple(v for v,t in zip(c,m) for _ in range(t)) for c in p)


def compress(p: Row):
    """Return the table of distinct runs and the positive multiplicities."""
    if not p:return (),()
    runs=[(r,len(list(xs))) for r,xs in groupby(zip(*p))]
    cols,counts=zip(*runs)
    return tuple(zip(*cols)),counts


def lift_step(p: Row, k: int, multiplicities):
    """Certificate for a single step, stretched at its source and target."""
    m=tuple(multiplicities)
    z=stretch(p,m)
    q=stretch(expand(p,k),m)
    r=control(p[-1])
    if k and r and m[r-1]>1:
        first=1+sum(m[:r-1])
        v=z[:-1]+(z[-1][:first]+(0,)*(len(z[-1])-first),)
        path=compressed_path(v,z)
        assert path is not None and replay_compressed(z,v,path)==v
    else:
        v=z
        path=[]
    assert expand(v,k)==q
    return path,v,q


def check_pair(p: Row,q: Row,multiplicities,*,literal=False):
    """Check both directions by independent greedy paths."""
    m=tuple(multiplicities)
    x,y=stretch(p,m),stretch(q,m)
    a=compressed_path(q,p)
    b=compressed_path(y,x)
    assert (a is None)==(b is None)
    if a is None:return False
    assert replay_compressed(p,q,a,literal=literal)==q
    assert replay_compressed(x,y,b,literal=literal)==y
    assert [(w.width,w.k,w.drops) for w in a]==[(w.width,w.k,w.drops) for w in b]
    return True


@lru_cache(512)
def next_rows(row):
    """Subordinate rows satisfying the ordinary address condition."""
    w=[0]*len(row)
    def generate(i):
        if i==len(row):
            yield tuple(w)
            return
        y=row[i]
        while y:
            w[i]=y
            yield from generate(i+1)
            y=w[y-1]
        w[i]=0
        yield from generate(i+1)
    return tuple(generate(0))


def starts(n,single):
    if n<1:raise ValueError('positive width required')
    for t in next_rows(tuple(range(n))):
        if not single or all(t[1:]):
            yield t


def patterns(n:int,*,single=True):
    """All compressed ordinary shapes. The all-zero row at the end is implicit."""
    def more(rows):
        yield tuple(zip(*rows))
        for v in next_rows(rows[-1]):
            if v!=rows[-1] and any(v):
                yield from more(rows+(v,))
    for t in starts(n,single):
        if any(t):
            yield from more((t,))
        else:
            yield tuple((0,) for _ in range(n))


def counts(n:int,*,single=True):
    """Count compressed shapes by number of distinct nonzero rows."""
    @lru_cache(None)
    def below(row):
        c=Counter({0:1})
        for y in next_rows(row):
            if y!=row and any(y):
                for k,v in below(y).items():
                    c[k+1]+=v
        return c
    c=Counter()
    for row in starts(n,single):
        for k,v in below(row).items():
            c[k+int(any(row))]+=v
    return dict(sorted(c.items()))


def total(h:int,n:int,*,single=False):
    """Exact number of h-row inputs, with repetitions and zero padding."""
    from math import comb
    if h<1:raise ValueError('positive height required')
    return sum(v*comb(h,k) for k,v in counts(n,single=single).items())
