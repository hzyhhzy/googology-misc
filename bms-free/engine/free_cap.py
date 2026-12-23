"""Upper estimates by merging disjoint rows, and matching diagonal lower streams."""
from __future__ import annotations
from free_bms import Row,compact_rows,control,expand,marked
from free_box import bypass
from free_proxy import width as proxy_width
from parents import diagonal


def groups(p: Row):
    """Greedily pack consecutive rows as long as their supports are disjoint."""
    used=set()
    now=[]
    for r in range(len(p[0])):
        a={i for i,c in enumerate(p) if c[r]}
        if not a:
            continue
        if used&a:
            yield tuple(now)
            now=[]
            used=set()
        now.append(r)
        used.update(a)
    if now:
        yield tuple(now)


def merged(p: Row):
    if not p:
        return ()
    g=list(groups(p)) or [(0,)]
    return tuple(tuple(sum(c[i] for i in r) for r in g) for c in p)


def disjoint(p: Row):
    return not ({c[-1] for c in p if c[-1]} & {a for c in p for a in c[:-1]})


def upper_width(p: Row):
    if not p:
        return 0
    q=merged(p)
    return min(len(q[0])-int(len(q[0])>1 and disjoint(q)),
               proxy_width(p),proxy_width(q))


def paths(p: Row):
    """Positive lower rows in the seam whose backwards orbit reaches the cut."""
    if not p or not (m:=control(p[-1])):
        return
    u=p[-1][m-1]
    for r in range(m-1):
        a=p[-1][r]
        v=set()
        while a>u:
            v.add(a)
            a=p[a-1][r]
        if a==u:
            yield r,frozenset(v)


def chain(p: Row):
    ends=[]
    for r,v in paths(p):
        t=max((w for u,w in ends if v<=u),key=len,default=())
        ends.append((v,t+(r,)))
    return max((w for v,w in ends),key=len,default=())


def diagonal_cap(p: Row):
    w=chain(p)
    if not w or upper_width(expand(p,2))>len(w):
        return
    h=len(p[0])
    return ((0,)*h,(1,)*(len(w)+1)+(0,)*(h-len(w)-1))


def shadows(p: Row):
    """A row-2 cut inheriting the same low cell can become a low cut."""
    if len(p[0])<2:
        return p
    dest={c[1] for c in p if c[1]}
    if not dest:
        return p
    if any(c[1] and c[0]!=p[c[1]-1][0] or any(t in dest for t in c[2:]) for c in p):
        return p
    return tuple((c[1],0)+c[2:] if c[1] else c for c in p)


def shadow_stream(p: Row):
    """Recognise the simplified periodic stream using its first two copies."""
    if not p or not (m:=control(p[-1])):
        return
    raw=expand(p,2)
    z=shadows(raw)
    if raw==z:
        return
    u=p[-1][m-1]
    n=len(p)
    seam=z[n-1]
    start=z[u-1]
    h=len(start)
    s=1+max((r for r,(a,b) in enumerate(zip(seam,start),1) if a!=b),default=0)
    if s>h:
        return
    q=z[:n-1]+(seam[:s-1]+(u,)+(0,)*(h-s),)
    if q!=p and expand(q,2)==z:
        return q


def shifted_head(p: Row):
    """Last controller hits the last old column; positive low chain goes to 1.

    The k-th term is bracketed by marked streams with an empty or fully
    attached header. This rule tests the one-column repeat case.
    """
    if len(p)!=3 or not (m:=control(p[-1])) or p[-1][m-1]!=2:
        return
    h=len(p[0])
    a,b,c=p
    d=c[:m-1]+b[m-1:]
    # d has a single inward link at the bottom and all higher exits at 1.
    if d[0]!=2 or any(x!=1 for x in d[1:]) or not b[0]:
        return
    return (a,(1,)*h,c)
