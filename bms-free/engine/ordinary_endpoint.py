"""Return into the endpoint of a second block. See ordinary-endpoint.zh-CN.md."""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, depths, expand, chain, natural
from ordinary_copies import relative, retreat
from ordinary_repeat import same
from ordinary_promote import Transfer

class Endpoint(NamedTuple):
    a:int
    d:int
    f:int
    e:int
    front:Row
    result:Row

    def verify(self,p: Row,k=2):
        a,d,f,e,s,q=self
        h=len(p[0]);n=len(p);gap=len(q)-a
        b=p[a];x=p[e-1];v=len(s)+1
        if f>1:
            t=Transfer(a,a+1,d,e,p[a:e],s[a:],f)
            t.check(p,k=k)
            inside=t.apply(p)
            assert covers(q,inside,tuple(range(1,len(s)+1))+tuple(range(len(s)+e-a,len(inside)+1)))
        else:
            assert covers(s,p[:e-1],tuple(range(1,a))+tuple(range(a+1,e)))
        hi=expand(q,2*k+1)
        im=list(range(1,a))
        u=a
        for i in range(k+1):
            im.append(u)
            L=2*(k-i)+1
            b=u+L*gap
            z=b+e-a-1
            w=u+v-a
            goal=hi[z-1][:f-1]+same(w,1,h-f+1)
            hi=retreat(hi,z,goal)
            im.extend(range(b,z+n-e))
            u=z+n-e
        assert covers(expand(p,k),hi,tuple(im)),(im,hi)
        return True

def endpoints(p: Row):
    n=len(p)
    if n<4:return
    y=p[-1]
    m=control(y)
    if m<2:return
    d=m-1
    a=y[d]
    if n<a+3 or p[a]!=(a,)*d+p[a-1][d:]:return
    for e in range(a+2,y[0]+1):
        x=p[e-1]
        if a not in x or any(a in c for c in p[a+1:e-1]):continue
        f=x.index(a)+1
        if f>d or x[d-1]!=a or a in x[d+1:]:continue
        if any(a<u<e or u==a and i>d+1 for c in p[e:] for i,u in enumerate(c,1)):continue
        if e not in chain(p,n,f-1):continue
        if any(c[0]<=a for c in p[a+1:e-1]):continue
        s=p[:a]+relative(p[a+1:e-1],a+1,a)
        if f>1:s+=(tuple(i-1 for i in x[:f-1])+(a,)+(0,)*(len(x)-f),)
        v=(a,)*(f-1)+x[f-1:]
        q=s+(v,)+relative(p[e:],e,len(s)+1)
        if natural(depths(q))!=q:continue
        yield Endpoint(a,d,f,e,s,q)
