"""Move a middle-row parent to the first row at a third-row cut.

A one-sided insertion before a connected suffix protects the new middle
root against third-row cuts. The other direction uses a marked target.
"""
from __future__ import annotations
from free_bms import Row,parse,fmt,validate,expand,marked
from free_triple import box2


def safe(p: Row,t: int,positive=True):
    """All references into the prefix come from the top component of t."""
    if not p or len(p[0])!=3 or not 1<=t<len(p) or p[t-1][2]:
        return False
    active={t}
    for i,(f,g,h) in enumerate(p[t:],t+1):
        if min((v for v in (f,g,h) if v),default=t)<t or (positive and not f):
            return False
        if h in active:
            if g not in active:
                return False
            active.add(i)
        elif t in (f,g,h):
            return False
    return len(active)>1


def insert(p: Row,t: int,positive=True):
    if not safe(p,t,positive):
        return
    return p[:t]+((t if positive else 0,t,0),)+tuple(
        tuple(x+1 if x else 0 for x in c) for c in p[t:])


def can_raise(p: Row):
    """Sufficient for N(raised)<=N(p), even if raised isn't marked."""
    if not p or len(p[0])!=3:
        return False
    f,q,t=p[-1]
    if not t or not t<=f<q or p[q-1][0]!=f:
        return False
    # The top row at t may be arbitrary: the promoted seam has to be bare.
    if p[t-1][2]:
        return False
    return safe(p[:-1],t)


def raised(p: Row):
    f,q,t=p[-1]
    return p[:-1]+((q,q,t),)


def upper(p: Row):
    if can_raise(p):
        q=raised(p)
        if marked(q):
            return q


def refine(p: Row,k: int):
    """Verify the entire chain of lower inequalities on the k-th actual term."""
    assert can_raise(p)
    f,q,t=p[-1]
    n=len(p)
    w=n-t
    a=expand(p,k)
    for j in range(k,0,-1):
        b=t+j*w
        v=q+(j-1)*w
        assert a[b-1][1:]==(v,0) and a[v-1][0]==a[b-1][0]
        s=insert(a,b)
        assert s
        c=box2(s,v,b-1)
        assert c
        # Omit the old template and both private columns, keeping its new copy.
        stop=b+b-v
        drop=set(range(v,b+1))|{stop+1}
        addr=[0]
        z=[]
        for i,col in enumerate(c,1):
            if i not in drop:
                assert not set(col)&drop
                z.append(tuple(addr[x] for x in col))
            addr.append(len(z))
        a=tuple(z)
    assert a==expand(raised(p),k),(fmt(p),k,fmt(a),fmt(expand(raised(p),k)))
    return a


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if u:=upper(p):
        from marked_fast import solve
        for j in range(5):
            refine(p,j)
        print(fmt(solve(u).answer))
    else:
        print('OUTSIDE')
