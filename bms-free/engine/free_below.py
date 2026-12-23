"""Compute every two-row projection below epsilon-zero, even on larger tables.

See free-below.zh-CN.md and free-below-bound.zh-CN.md. Physical positions
with a weight other than one have no incoming edges and no high parent.
The nested limit indices in this file are symbolic, never a sample bound.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from free_bms import Row,parse,fmt,validate
from free_decide import large,large_projection,compare_projection,passive,BIG,_flags
from free_frontier import earliest
from free_cnf import (Ordinal,ZERO,ONE,OMEGA,omega,log,add,lead,mul_power,rounded,
                      approach,sup,gap_bound,encode,show)


class Flow(NamedTuple):
    table: Row
    weights: tuple[Ordinal,...]
    original: frozenset[int]
    calls: frozenset[int]
    gaps: frozenset[int]
    ends: frozenset[int]


def opening(p,weights,marks,v=ZERO):
    """Use the bare opening at zero, otherwise e G L_e^v D at each high return."""
    q=[];w=[]
    addr=[0,0]
    original=set();calls=set();gaps=set();ends=set()
    for i,(f,g) in enumerate(p[1:],2):
        a=len(q)+1
        if i in marks:original.add(a)
        if f==1:calls.add(a)
        q.append((addr[f],addr[g]))
        w.append(weights[i-1])
        addr.append(a)
        if v and g==1:
            assert w[-1]==ONE
            gaps.add(a+1)
            ends.add(a+3)
            q.extend(((0,0),(a,0),(0,0)))
            w.extend((ONE,v,ONE))
    return Flow(tuple(q),tuple(w),frozenset(original),frozenset(calls),
                frozenset(gaps),frozenset(ends))


@lru_cache(60000)
def series(p,weights,m,t,b=0):
    """Read only the part after the boundary b. Use t for the next limit."""
    ans=ZERO
    if m:
        for i in range(b+1,len(p)+1):
            z=step(p[:i],weights[:i],frozenset(j for j in m if j<=i),t)
            ans=add(ans,z)
    return ans


@lru_cache(60000)
def step(p,weights,m,t):
    """Return the ordinal increment of a single physical position."""
    if not m:return ZERO
    n=len(p)
    f,g=p[-1]
    if not (f or g):return weights[-1] if n in m else ZERO
    a,r=earliest(p,n-1)
    start=a+int(r>1)
    if start>max(m):return ZERO
    if a>1:
        q=((0,0),)+tuple((u-a+1 if u else 0,v-a+1 if v else 0) for u,v in p[a:])
        s=frozenset(j-a+1 for j in m if j>=start)
        return step(q,weights[a-1:],s,t)
    if r>1:
        u=passive(p,m-{1})
        w=tuple(weights[i-1] if i else ONE for i in u.origin[1:])
        return series(u.table,w,u.marks,t,u.boundary)
    assert g!=1 and weights[0]==ONE,(p,weights,m)
    if (f,g)==(1,0):
        return mul_power(series(p[:-1],weights[:-1],m,t),weights[-1])
    # An active ordinary cut. The bare opening determines the first colour.
    raw=opening(p,weights,m)
    w=step(raw.table,raw.weights,raw.calls,t)
    assert w>=OMEGA and w==lead(w),(p,w)
    # The whole prefix can be huge even when the requested increment is
    # small. In that case no effective high packet can reach this step.
    huge=BIG in _flags(p[:-1],frozenset({1}))
    assert not huge or 1 not in m
    pre=ZERO if huge else series(raw.table[:-1],raw.weights[:-1],raw.calls-{len(raw.table)},t)
    ell=add(pre,w)
    y=omega(ell)
    if m=={1}:return y
    old=series(p[:-1],weights[:-1],m-{1,n},t)
    h=w
    if not any(g==1 for _,g in p):
        k=step(raw.table,raw.weights,raw.original,t)
        mu=log(k) if k else ZERO
    else:
        # The parameter below log Y is cofinal through successors. Resolve
        # every inner limit at t+1 before removing the local parameter t.
        v=ONE if huge else add(approach(ell,t),ONE)
        q=opening(p,weights,m,v)
        def flow(s):
            return step(q.table,q.weights,s,t+1)
        z=sup(flow(q.ends),t)
        gap=flow(q.gaps)
        v0=sup(log(gap),t) if gap else ZERO
        kg=flow(q.original)
        mu=sup(log(kg),t) if kg else ZERO
        if huge or v0<y:v0=ZERO
        h=max(w,z,v0)
        assert h==lead(h) and gap_bound(v0,w,t)<=h,(
            fmt(p),m,show(w),show(ell),show(v0),show(z),show(mu))
    u=add(log(old) if old else ZERO,h)
    a=omega(max(u,rounded(mu,h)))
    return max(y,a) if 1 in m else a


def projection(p,marks,b=0):
    """Selected increment after b. None means this increment reaches epsilon-zero."""
    m=frozenset(marks)
    if large_projection(p,m,b):return None
    return encode(series(p,(ONE,)*len(p),m,1,b))


def through_epsilon(p,marks,b=0):
    """Selected increment when at most epsilon-zero, otherwise None."""
    from parents import diagonal
    m=frozenset(marks)
    s=compare_projection(p,m,b)
    if s==0:return diagonal(2,2)
    if s<0:return encode(series(p,(ONE,)*len(p),m,1,b))


def normalize(p):
    if large(p):return None
    m=frozenset(i for i,c in enumerate(p,1) if not c[0])
    return encode(series(p,(ONE,)*len(p),m,1))


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--marks',nargs='+',type=int)
    cli.add_argument('--boundary',type=int,default=0)
    args=cli.parse_args()
    try:
        p=parse(' '.join(args.columns))
        validate(p)
        marks=[i for i,c in enumerate(p,1) if not c[0]] if args.marks is None else args.marks
        q=through_epsilon(p,marks,args.boundary)
        print('> epsilon_0' if q is None else fmt(q) if q else '0')
    except ValueError as err:
        cli.error(str(err))
