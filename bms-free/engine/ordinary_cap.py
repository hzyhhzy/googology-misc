"""An infinite upper and lower comparison at the three-column diagonal.

This family has two interleaved top-row roots. See ordinary-cap.zh-CN.md.
Tuple entries are absolute parent positions throughout.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, natural, depths, expand, covers, diagonal, standard
from ordinary_order import canonical
from ordinary_promote import transfers


def start(h:int,n:int):
    return (((0,)*h,(1,)*h,(2,)*(h-1)+(0,),(3,)*h)
            +tuple((4+i,)*(h-1)+(3,) for i in range(n-1)))


def leaves(h:int,A:int,u:int,L:int):
    return (((A,)*(h-2)+(1,1),)
            +tuple((u+i,)*(h-1)+(1,) for i in range(L)))


def ceiling(h:int,n:int,L:int):
    if h<4 or n<1 or L<1:raise ValueError('need h>=4, n>=1, L>=1')
    a=3+n
    w=a+L+1
    return (start(h,n)+leaves(h,a,a+1,L)+
            ((w,)*(h-3)+(3,)*3,(w+1,)*h))


def auxiliary(h:int,n:int,L:int,k:int):
    a=n+3
    u=a+k+1
    return (start(h,n+k)+leaves(h,a,u,L)+
            ((u+L,)*(h-3)+(a,0,0),))


def replay(h:int,n:int,L:int,k:int):
    """The k-th comparison is made at an index at least L+2."""
    k=max(k,L+2)
    p=ceiling(h,n,L)
    g=auxiliary(h,n,L,k)
    a=n+3
    u=a+k+1
    assert natural(depths(p))==p and natural(depths(g))==g
    assert covers(diagonal(h,3),p,(3,len(p)-1,len(p)))
    pos=tuple(range(1,a+1))+tuple(range(u,u+L+k+2))
    assert covers(expand(p,k),expand(g,1),pos)
    w=next(t for t in transfers(g,issue=(h-2,2,u))
           if len(t.block)==L+1 and t.hit==h-2)
    assert w.check(g)
    y=w.apply(g)
    z=next(t for t in transfers(y,issue=(h-1,1,4+L))
           if len(t.block)==n+k+1 and t.hit==h-1)
    assert z.check(y)
    s=z.apply(y)
    assert canonical(s) and standard(s) and s<diagonal(h,3)
    return g,y,s


class Cap(NamedTuple):
    n:int
    L:int
    positions:tuple[int,...]
    result:Row

    def verify(self,p:Row,k=2):
        h=len(p[0])
        d=p[-1][-1]
        assert self.result==diagonal(h,3)
        assert d and covers(self.result,p,(p[d-1][-1],d,len(p)))
        assert covers(p,ceiling(h,self.n,self.L),self.positions)
        replay(h,self.n,self.L,k)
        return True


def match(p:Row,q:Row,*,nodes=600):
    """Try a direct cover. The final chain of three has forced positions."""
    links=[tuple(frozenset(chain(q,i,j)) for j in range(len(p[0])))
           for i in range(1,len(q)+1)]
    d=p[-1][-1]
    forced={p[d-1][-1]:3,d:len(q)-1,len(p):len(q)}
    pos=[0]
    def rec(i):
        nonlocal nodes
        if i>len(p):return tuple(pos[1:])
        last=min(w-v+i for v,w in forced.items() if v>=i)
        first=forced.get(i,pos[-1]+1)
        for a in range(first,last+1):
            if nodes<=0:return
            nodes-=1
            if all(not y or pos[y] in links[a-1][j] for j,y in enumerate(p[i-1])):
                pos.append(a)
                hit=rec(i+1)
                if hit:return hit
                pos.pop()
    return rec(1)


def cap(p:Row):
    if len(p)<3 or len(p[0])<4:return
    h=len(p[0])
    a=p[-1][-1]
    if not a or not 0<p[a-1][-1]<=3:return
    for n,L in ((1,1),(len(p),len(p))):
        q=ceiling(h,n,L)
        pos=match(p,q)
        if pos and covers(p,q,pos):
            return Cap(n,L,pos,diagonal(h,3))
