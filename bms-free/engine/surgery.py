"""Rank-preserving splits, merges and certificates from basic sequences."""
from __future__ import annotations
from collections import deque
from functools import lru_cache
from parents import Row, validate, control, covers, standard, expand, chain
from periodic import witness


def split_at(a: Row, pos: int, d: int, *, retain=None) -> Row | None:
    """Direct the first d rows through a core retaining at least d rows."""
    if not 1<=pos<=len(a):
        return None
    old=a[pos-1]
    h=len(old)
    if retain is None:
        retain=d
    if not 0<=d<=retain<control(old):
        return None
    if d+1<h and any(c[d+1]==pos for c in a[pos:]):
        return None
    root=old[:retain]+(0,)*(h-retain)
    leaf=(pos,)*d+old[d:]
    b=(a[:pos-1]+(root,leaf)+
       tuple(tuple(x+(x>pos) for x in c) for c in a[pos:]))
    try:
        validate(b)
    except ValueError:
        return None
    return b


def merge_at(b: Row,pos: int) -> Row | None:
    """Return the unique inverse at pos if the neighbouring pair is a split."""
    if not 1<=pos<len(b):
        return None
    core,leaf=b[pos-1:pos+1]
    d=control(core)
    if d>=control(leaf) or leaf[:d]!=(pos,)*d or pos in leaf[d:]:
        return None
    if any(pos+1 in c for c in b[pos+1:]):
        return None
    x=core[:d]+leaf[d:]
    a=(b[:pos-1]+(x,)+tuple(tuple(t-(t>pos) for t in c) for c in b[pos+1:]))
    try:
        validate(a)
    except ValueError:
        return None
    return a if split_at(a,pos,d)==b else None


def erase_before(b: Row, pos: int) -> Row | None:
    """Remove an unreferenced column just before a stronger control."""
    if not 1<=pos<len(b) or any(pos in c for c in b[pos:]):
        return None
    r=control(b[pos])
    if not r:
        return None
    u=b[pos][r-1]
    # It can be placed at the root of a fresh intervening copy.
    for j,t in enumerate(b[pos-1]):
        if t and t not in chain(b,pos+1 if j<r-1 else u,j):
            return None
    return b[:pos-1]+tuple(tuple(x-(x>pos) for x in c) for c in b[pos:])


def transfer_low(b: Row,pos: int) -> Row | None:
    """Move all incoming low edges of an absorbed earlier column to its successor."""
    if not 1<=pos<len(b) or not b[pos-1][0] or b[pos-1][0]!=b[pos][0]:
        return None
    if not any(c[0]==pos for c in b[pos+1:]):
        return None
    if any(pos+1 in c or pos in c[1:] for c in b[pos+1:]):
        return None
    changed=b[:pos+1]+tuple(((pos+1 if c[0]==pos else c[0]),)+c[1:] for c in b[pos+1:])
    return erase_before(changed,pos)


def absorb_peak(b: Row,pos: int) -> Row | None:
    """Contract (a,[a]_d,[a+1]_r) under the incoming-degree condition."""
    if not 1<=pos<=len(b)-2:
        return None
    a,v,last=b[pos-1:pos+2]
    h=len(a)
    d,r=control(v),control(last)
    if not control(a)<=d<r or v[:d]!=(pos,)*d or last[:r]!=(pos+1,)*r:
        return None
    if any(pos in c[d+1:] or pos+1 in c or pos+2 in c for c in b[pos+2:]):
        return None
    return (b[:pos]+((pos,)*r+(0,)*(h-r),)
            +tuple(tuple(t-(t>pos) for t in c) for c in b[pos+2:]))


def moves(a: Row, *, include_zero=True, allow_last=True):
    for i in range(1,len(a)):
        b=erase_before(a,i)
        if b is not None:
            yield ('erase',i,0),b
        b=transfer_low(a,i)
        if b is not None:
            yield ('transfer',i,0),b
        b=absorb_peak(a,i)
        if b is not None:
            yield ('peak',i,control(a[i])),b
        b=merge_at(a,i)
        if b is not None:
            yield ('merge',i,control(a[i-1])),b
    for i,c in enumerate(a,1):
        if i<len(a) or allow_last:
            for d in range(int(not include_zero),control(c)):
                b=split_at(a,i,d)
                if b is not None:
                    yield ('split',i,d),b


def variants(a: Row, depth=1, zero=True, last=False, max_size=None):
    """Finite neighbourhood. Histories witness actual rank identities."""
    q=deque([a])
    paths={a:()}
    while q:
        u=q.popleft()
        path=paths[u]
        if len(path)>=depth:
            continue
        for m,v in moves(u,include_zero=zero,allow_last=last):
            if v in paths or max_size and len(v)>max_size:
                continue
            paths[v]=path+(m,)
            q.append(v)
    return paths


def apply_moves(a: Row,path) -> Row:
    for op,i,d in path:
        if op=='split':
            a=split_at(a,i,d)
        else:
            a={'merge':merge_at,'erase':erase_before,'transfer':transfer_low,'peak':absorb_peak}[op](a,i)
        assert a is not None
    return a


def from_variants(v,w):
    """Prove rank(v)<=rank(w) using one periodic embedding or split identities."""
    for a,p in v.items():
        if a in w:
            return p,w[a],None
    for a,p in v.items():
        for b,q in w.items():
            if not a or not b or not control(a[-1]) or not control(b[-1]):
                continue
            f=witness(a,b)
            if f is not None:
                return p,q,f
    return None


def two_ways(a,b,depth=1,**params):
    v=variants(a,depth,**params)
    w=variants(b,depth,**params)
    return from_variants(v,w),from_variants(w,v)


def check_proof(a,b,proof):
    p,q,f=proof
    c,d=apply_moves(a,p),apply_moves(b,q)
    return c==d if f is None else f.check(c,d)

def expose(b: Row,pos: int) -> Row | None:
    """Insert the high column of an externally used neighbour when admissible."""
    if not 1<=pos<=len(b)-2:
        return None
    a,v,last=b[pos-1:pos+2]
    h=len(a)
    d,r=control(v),control(last)
    if not 1<=d<r or control(a)>d or v[:d]!=(pos,)*d:
        return None
    k=sum(x==pos+1 for x in last)
    if k>d and k!=r or last[:r]!=(pos+1,)*k+(pos,)*(r-k):
        return None
    tail=b[pos+2:]
    if not any(pos+1 in c for c in tail):
        return None
    if any(pos+2 in c or pos in c[d+1:] or pos+1 in c[d+1:] for c in tail):
        return None
    return b[:pos]+((pos,)*r+(0,)*(h-r),)+tuple(
        tuple(t+(t>pos) for t in c) for c in b[pos:])

def contract_interval(row: Row,a: int,b: int) -> Row | None:
    """Replace columns a+1,...,b by [a]_s. Addresses a,b are inclusive, 1-based."""
    if not 1<=a<b<=len(row) or b==a+1:
        return None
    h=len(row[0])
    s=control(row[b-1])
    if not s:
        return None
    u=row[b-1][s-1]
    if u<a:
        return None
    # All intermediate columns have lower control. Any edge leaving on
    # their left must still be recoverable on the anchor's chain.
    for c in row[a:b-1]:
        if control(c)>=s:
            return None
        if any(0<x<a and x not in chain(row,a,j) for j,x in enumerate(c)):
            return None
    degree=0
    for c in row[b:]:
        for j,x in enumerate(c,1):
            if a<x<=b:
                return None
            if x==a:
                degree=max(degree,j)
    if u!=a:
        d=max(control(row[a-1]),degree-1)
        if d>=s or d and a not in chain(row,u,d-1):
            return None
    return (row[:a]+((a,)*s+(0,)*(h-s),)+
            tuple(tuple(x-(b-a-1) if x>b else x for x in c) for c in row[b:]))


def interval_reductions(row: Row):
    """All strict contractions, trying longer intervals first."""
    for width in range(len(row),2,-1):
        for a in range(1,len(row)-width+2):
            b=a+width-1
            z=contract_interval(row,a,b)
            if z is not None:
                yield a,b,z
