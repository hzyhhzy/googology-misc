"""A return to an internal column H and a further return to an older A.

Two successive descents at different rows recover the original period.
See ordinary-outer.zh-CN.md. Tables use absolute parent addresses.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, depths, expand, lower, natural
from ordinary_copies import relative, retreat
from ordinary_repeat import same


class Outer(NamedTuple):
    a:int
    hpos:int
    d:int
    f:int
    m:int
    stem:Row
    result:Row

    def verify(self,p: Row,k=2):
        a,c,d,f,m,s,q=self
        n=len(p);h=len(p[0]);v=len(s)
        front=s+relative(p[c:],c+1,v+1)
        assert covers(q,front,tuple(range(1,v+1))+(len(front),))
        j=n-c-2
        if f>1:
            low=lower(p)
            assert low[-1][:f]==p[-1][:f]
            low=low[:-1]+(low[-1][:f]+(0,)*(h-f),)
            assert covers(low,lower(p),range(1,n+1))
            assert covers(expand(s,k),expand(low,k),tuple(range(1,c))+tuple(c+t*(n-c)+i for t in range(k+1) for i in range(1,n-c)))
        else:
            assert covers(s,p[:-1],tuple(range(1,c))+tuple(range(c+1,n)))
        # upper
        gap=len(q)-a
        hi=expand(q,2*k+2)
        im=list(range(1,a))
        r=a
        for t in range(k+1):
            H=r+c-a
            im.extend(range(r,H+1))
            w=r+gap
            e=r+(2*(k-t)+2)*gap
            goal=hi[e-1][:d]+same(H,1,h-d)
            hi=retreat(hi,e,goal)
            im.extend(range(e,e+j+1))
            if t==k:break
            z=e+j+1
            hi=retreat(hi,z,hi[z-1][:f-1]+same(w,1,h-f+1))
            r=z
        assert covers(expand(p,k),hi,tuple(im)),(hi,im)
        return True

def outer(p: Row):
    n=len(p)
    if n<4:return
    x=p[-1];m=control(x)
    if m<3:return
    a=x[m-1]
    for c in sorted(set(x[:m-1])):
        if not a<c<=n-2:continue
        b=c+1;d=p[c].count(c)
        if not d or p[c][:d]!=(c,)*d:continue
        top=p[c-1][:d]+p[c][d:]
        if top[:d+1]!=p[c-1][:d+1] or any(y and top[j]!=y for j,y in enumerate(p[c-1])):
            continue
        f=x.index(c)+1;l=f-1+x.count(c)
        if f>d or l!=d+1:continue
        if any(t[0]<b or c in t for t in p[b:-1]):continue
        s=p[:c-1]+(top,)+relative(p[b:-1],b,c)
        if f>1:
            s+=(tuple(y-1 for y in x[:f-1])+(c,)+(0,)*(len(x)-f),)
        q=s+((c,)*(f-1)+x[f-1:],)
        if natural(depths(q))!=q:continue
        yield Outer(a,c,d,f,m,s,q)


def windows(p: Row,*,reverse=False):
    """Use a prefix identity when its right context avoids the interval."""
    for e in range(len(p),3,-1):
        for t in outer(p[:e]):
            c=t.hpos
            if any(c<y<=e or y==c and i>t.d+1
                   for col in p[e:] for i,y in enumerate(col,1)):
                continue
            q=t.result+relative(p[e:],e+1,len(t.result)+1)
            if q==p or (len(q)==len(p) and q<p)!=reverse:
                continue
            if natural(depths(q))==q:
                yield t,q
