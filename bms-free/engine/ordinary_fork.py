"""Keep low references on an earlier head while lifting a high occurrence.

The two sides may still have columns that refer to positions inside the
lifted branch. Full proof and exact restrictions in ordinary-fork.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, covers, control, depths, natural, expand, validate
from ordinary_repeat import add_before, repeat
from ordinary_gap import opposite
from ordinary_bridge import candidate, lift
from ordinary_spacer import spacer
from ordinary_siblings import reaches
from surgery import split_at
import flex
import periodic


def drop(p: Row,a: int,b: int):
    return p[:b-1]+tuple(tuple(a if y==b else y-int(y>b) for y in c) for c in p[b:])


def mixed(p: Row,a: int,b: int):
    """rho(p) <= rho(result). References to a through t are permitted."""
    if not 1<=a<b<len(p):
        return None
    t=p[b-1].count(a)
    if not t or p[b-1]!=(a,)*t+p[a-1][t:]:
        return None
    last=None
    for col in p[b:]:
        if a in col[t:] or any(a<y<b for y in col):
            return None
        if b in col:
            last=col
    if not last or b not in last[t:]:
        return None
    q=drop(p,a,b)
    validate(q)
    return q


def replay(p: Row,a: int,b: int,k:int):
    q=mixed(p,a,b)
    assert q
    m=control(p[-1])
    u=p[-1][m-1] if m else len(p)
    if u==b:
        n=len(q)-a
        im=tuple(range(1,b))+tuple(a+n*(i+1)+v for i in range(k+1)
                                    for v in (0,*range(b-a,n)))
        assert covers(expand(p,k),expand(q,k+1),im)
    else:
        extra=int(b in p[-1])
        assert not extra or u<a
        w=expand(p,k+extra)
        if extra:
            delta=(k+1)*(len(p)-u)
            w=drop(w,a+delta,b+delta)
        for i in range(k if u<=a else 0,-1,-1):
            delta=i*(len(p)-u)
            w=mixed(w,a+delta,b+delta)
            assert w
        assert w==expand(q,k+extra)
    return True


class Fork(NamedTuple):
    a:int
    e:int
    start:int
    first:int
    t:int
    cut:int
    raw:Row
    result:Row
    down:str
    up:str

    def verify(self,p: Row,k=2):
        a,e,f,b,t,cut,z,q,down,up=self
        assert natural(depths(q))==q
        w=repeat(p,f,e) if f<=e else p
        assert replay(z,a,b,k) and drop(z,a,b)==w
        if down=='split':
            assert split_at(q,a,t-1,retain=control(p[a-1]))==z
        elif down=='bridge':
            assert lift(z,a,e).result==q
        else:
            assert spacer(z[:e],a).verify(k)
            assert not any(a<y<=e or (y==a and j>t) for c in z[e:]
                           for j,y in enumerate(c,1))
        if up=='base':
            assert f==a+1
            assert covers(p[:cut],q[:cut+1],tuple(range(1,a))+tuple(range(a+1,cut+2)))
        else:
            assert up==opposite(p,q,a,e)
        return True


def forks(p: Row):
    """A tail after a high use may refer back to the earlier, lifted node."""
    n=len(p)
    if n<5:
        return
    for e in range(3,n):
        for a in chain(p,e,0):
            if a==1:
                break
            info=candidate(p,a,e)
            if not info:
                continue
            peak,r=info
            t=r+1
            if t>=len(p[0]):
                continue
            f=e+1
            w=p
            if p[e][0]>a:
                f=e
                while f>a and p[f-1][0]>a:
                    f=p[f-1][0]
                if p[e][0]<f or p[f-1][0]!=a:
                    continue
                w=add_before(p,f,e)
            if any(a<y<=e for c in w[e:] for y in c):
                continue
            cut=next((i for i in range(len(w),e,-1) if a in w[i-1][t:]),0)
            if not cut or not any(a in c for c in w[cut:]):
                continue
            v=(a,)*t+p[a-1][t:]
            b=e+1
            z=w[:e]+(v,)+tuple(tuple(b if y==a and i<=cut else y+int(y>e)
                                      for y in c) for i,c in enumerate(w[e:],e+1))
            if natural(depths(z))!=z or not mixed(z,a,b):
                continue
            q=peak+tuple(tuple(y-(e-a) if y>e else y for y in c) for c in z[e:])
            if natural(depths(q))!=q:
                continue
            if e==a+1 and split_at(q,a,r,retain=control(p[a-1]))==z:
                down='split'
            elif lift(z,a,e):
                down='bridge'
            elif spacer(z[:e],a):
                down='spacer'
            else:
                continue
            j=cut-(e-f+1)
            if (f==a+1 and not any(a<y<=j for c in p[j:] for y in c)
                    and covers(p[:j],q[:j+1],tuple(range(1,a))+tuple(range(a+1,j+2)))):
                up='base'
            else:
                up=opposite(p,q,a,e)
            if up:
                yield Fork(a,e,f,b,t,j,z,q,down,up)
