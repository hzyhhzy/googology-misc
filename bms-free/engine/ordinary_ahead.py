"""Normalize a fixed interval in the positive children of a BM4 table.

Addresses throughout. The check at k=1 is reused on a prefix, or the change
is applied independently to the successive blocks of every positive child.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, expand, covers, depths, natural, chain
from interior import splice
from ordinary_repeat import bypass
from ordinary_siblings import erase
from ordinary_shadow import shadow


class Ahead(NamedTuple):
    b:int
    c:int
    result:Row
    def verify(self,p: Row,k=2):
        assert k>=1
        z=expand(p,k)
        v=next(w for w in erase(z,verify=True) if (w.start,w.retained)==self[:2])
        assert v.result==expand(self.result,k)
        return True


def ahead(p: Row):
    m=control(p[-1])
    if not m:
        return
    u=p[-1][m-1]
    if u<=1:
        return
    # All earlier siblings ending before u are left untouched by copying.
    for b,c,e,_ in erase(expand(p,1)):
        if c<=u and e>=len(p):
            yield Ahead(b,c,splice(p,b,c-1,()))


class SlideCopies(NamedTuple):
    a:int
    v:int
    d:int
    direct:bool
    result:Row
    def verify(self,p: Row,k=2):
        a,v,d,direct,q=self
        u=p[-1][control(p[-1])-1]
        assert covers(q,p,tuple(range(1,a))+tuple(range(v,len(p)+1)))
        z=expand(p,k)
        for t in range(k,-1,-1):
            sh=t*(len(p)-u)
            if t==k and direct:
                z=bypass(z,a+sh)
                assert z
            else:
                s=shadow(z,a+sh,v+sh,d)
                assert s
                z=s.result
            assert natural(depths(z))==z
        assert z==expand(q,k)
        return True


def slides(p: Row):
    """A downward step at a point to the left of an otherwise live branch."""
    m=control(p[-1])
    if m<2 or len(p)<5:
        return
    u=p[-1][m-1]
    l=control(p[-2])
    if not l or p[-2][l-1]<u:
        return
    for v in chain(p,len(p),0):
        if v<=u+1:
            break
        if v+1==len(p) or (v+1) not in chain(p,len(p),0):
            continue
        c=p[v]
        for d in range(1,len(c)):
            if c[d]!=v:
                break
            for a in chain(p,v,d-1):
                if a<=u:
                    break
                if v!=a+1 or p[a-1][d:]!=p[v-1][d:]:
                    continue
                if any(a<=y<v for col in p[v:] for y in col):
                    continue
                direct=bypass(p[:-1],a) is not None
                if not direct:
                    if p[-2][l-1]<v or p[-2][l-1]==v and l<=d:
                        continue
                    if v+2==len(p) and l==d+1:
                        continue
                assert p[v-1][:d]==(a,)*d
                q=p[:a]+tuple(tuple(y-(v-a) if y>=v else y for y in col) for col in p[v:])
                if natural(depths(q))==q:
                    yield SlideCopies(a,v,d,direct,q)

class Loop(NamedTuple):
    a:int
    d:int
    result:Row

    def verify(self,p: Row,k=2):
        from ordinary_repeat import open_bypass
        from ordinary_siblings import reaches
        a,d,q=self
        z=open_bypass(expand(p,k),a)[-1]
        if not k:
            assert z==q[:-2]
            return True
        n=len(q)
        for i in range(1,k):
            b=n+i-1
            c=b+len(p)-a-1
            assert reaches(z[:b-1]+(z[c-1],),z[:c-1],verify=True)
            z=splice(z,b,c-1,())
        assert z[:n-2+k]==expand(q,k-1)
        assert reaches(expand(q,k),z,verify=True)
        return True


def loop(p: Row):
    """[H]_(d+2) after a branch with root (H^d, tail(H))."""
    from ordinary_repeat import same
    h=len(p[0])
    m=control(p[-1])
    d=m-2
    a=p[-1][0]
    if m<3 or p[-1]!=same(a,m,h) or a+2>=len(p):
        return None
    if p[a]!=(a,)*d+p[a-1][d:]:
        return None
    z=bypass(p[:-1],a)
    if not z:
        return None
    new=(a,)*(d+1)+p[a-1][d+1:]
    q=z+(new,same(len(z)+1,m,h))
    if natural(depths(q))==q:
        return Loop(a,d,q)
    return None
