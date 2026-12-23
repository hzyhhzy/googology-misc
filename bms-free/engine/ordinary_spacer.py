"""Lift the last high tail to a previous column by recycling copies of a prefix.

Original parent addresses. The proof of the upper bound uses a descent to
a finite target and the transport lemma, followed by a copied segment.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, control, covers, depths, expand, natural, validate
from ordinary_siblings import reaches
from ordinary_repeat import add_before, repeat
from ordinary_copies import relative, retreat
from ordinary_bridge import candidate
from interior import splice


class Spacer(NamedTuple):
    p:Row
    b:int
    r:int
    g:Row
    q:Row
    d:int

    def upper(self,k: int):
        p,b,r,g,q,d=self
        a=g[-1][r]
        h=len(p[0])
        w=b-a
        e=len(p)-b
        L=k*(1+d)+d
        top=expand(q,L)
        small=expand(q,d)
        assert reaches(q,g,verify=True)
        assert small==g or reaches(small,g,verify=True)
        im=list(range(1,a))
        base=a
        for i in range(k+1):
            im.extend(range(base,base+w))
            far=base+(L-d)*w
            # Transport the descent Q[d] -> G, mapping the old cut to 'far'.
            new=top[:far+w-1]+relative(g[b-1:],a,far)
            pos=tuple(range(1,a))+tuple(range(far,far+len(small)-a+1))
            assert covers(small,top,pos)
            validate(new)
            im.extend(range(far+w,far+w+e))
            if i==k:
                return new,tuple(im)
            x=len(new)
            v=new[-1][:r]+(base+w,)+(0,)*(h-r-1)
            top=retreat(new,x,v)
            base=x
            L-=1+d
            top=top[:base+(L+1)*w-1]
        raise AssertionError

    def verify(self,k=2):
        p,b,r,g,q,d=self
        assert covers(q,p,tuple(range(1,b))+(len(p),))
        hi,im=self.upper(k)
        assert covers(expand(p,k),hi,im),(p,q,im,hi)
        return True


def spacer(p: Row,b:int):
    z=candidate(p,b,len(p))
    if not z:
        return None
    q,r=z
    x=p[-1]
    m=control(x)
    if r>=m-1 or natural(depths(q))!=q:
        return None
    a=x[m-1]
    w=b-a
    g=p[:-1]+(x[:r]+(a,)+(0,)*(len(x)-r-1),)
    t=expand(q,1)
    for c in p[b-1:-1]:
        for j,y in enumerate(c):
            if a<=y<b and y not in chain(t,y+w,j):
                return None
    if not reaches(q,g):
        return None
    d=(len(g)-a)//w
    return Spacer(p,b,r,g,q,d)


class Raise(NamedTuple):
    step:Spacer
    original:Row
    start:int
    result:Row

    def verify(self,k=2):
        p,b,r,g,q,d=self.step
        x=len(p)
        w=self.original
        if self.start<=x:
            w=repeat(w,self.start,x)
        assert w[:x]==p
        assert not any(b<y<=x or y==b and i>r+1 for c in w[x:]
                       for i,y in enumerate(c,1))
        assert splice(w,b,x,q[-1:],head=True)==self.result
        assert natural(depths(self.result))==self.result
        return self.step.verify(k)


def raises(p: Row):
    for x in range(3,len(p)+1):
        if control(p[x-1])<3:
            continue
        for b in chain(p,x,0):
            if b==1:
                break
            step=spacer(p[:x],b)
            if not step:
                continue
            start=x+1
            w=p
            if x<len(p) and p[x][0]>b:
                start=x
                while p[start-1][0]>b:
                    start=p[start-1][0]
                if p[x][0]<start or p[start-1][0]!=b:
                    continue
                w=add_before(p,start,x)
            if any(b<y<=x or y==b and i>step.r+1 for c in w[x:]
                   for i,y in enumerate(c,1)):
                continue
            ans=splice(w,b,x,step.q[-1:],head=True)
            if natural(depths(ans))==ans:
                yield Raise(step,p,start,ans)
