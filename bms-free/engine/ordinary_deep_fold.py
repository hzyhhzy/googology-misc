"""Fold a return through H and a still earlier cut A using a sample before B.

The short form can keep the endpoint X for unrestricted later references.
See ordinary-deep-fold.zh-CN.md. All positions and row numbers are one-based.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, chain, depths, natural, expand, validate
from ordinary_copies import retreat, relative
from ordinary_repeat import same
from surgery import split_at


def sample(p:Row,c:int,b:int,e:int,f:int,s:int):
    """The block J(c) followed by a terminal at row f, at a prescribed s."""
    def put(y):
        return c if y==b else y+s-b-1 if y>b else y
    m=len(p[0])
    body=tuple(tuple(map(put,x)) for x in p[b:e-1])
    last=tuple(map(put,p[e-1][:f-1]))+same(c,1,m-f+1)
    return body+(last,)


class DeepFold(NamedTuple):
    a:int
    c:int
    b:int
    e:int
    d:int
    f:int
    s:int
    active:bool
    result:Row

    def front(self,p):
        a,c,b,e,d,f,s,active,q=self
        return p[:b-1]+(p[b-1][:f-1]+p[e-1][f-1:],)

    def upper(self,p:Row,k:int):
        """No later context. Literal descents on the right, then ancestor cover."""
        a,c,b,e,d,f,s,active,q=self
        v=self.front(p)
        gap=b-a
        h=len(p[0])
        if active:
            assert covers(v,q[:b+1],tuple(range(1,b))+(b+1,))
        z=expand(v,2*k+2)
        im=list(range(1,a))
        start=a
        for i in range(k+1):
            H=start+c-a
            im.extend(range(start,start+gap))
            early=start+gap
            y=start+(2*(k-i)+2)*gap
            z=retreat(z,y,z[y-1][:d]+same(H,1,h-d))
            im.append(y)
            head=y+s-c
            gate=head+e-b-1
            im.extend(range(head,gate))
            if i==k:break
            z=retreat(z,gate,z[gate-1][:f-1]+same(early,1,h-f+1))
            start=gate
        assert covers(expand(p[:e],k),z,im),(p,self,k,im,z)
        return z,tuple(im)

    def verify(self,p:Row,k=2,*,context=True):
        a,c,b,e,d,f,s,active,q=self
        assert k>=0
        assert natural(depths(q))==q
        if active:
            assert covers(q,p,tuple(range(1,b+1))+tuple(range(e,len(p)+1)))
        else:
            lo=split_at(q,b,f-1,retain=d)
            assert lo and covers(lo,p,tuple(range(1,b+1))+tuple(range(e,len(p)+1)))
        self.upper(p,k)
        if not context or e==len(p):return True
        m=control(p[-1])
        cut=p[-1][m-1] if m else len(p)
        u=expand(p,k)
        for i in (range(k,-1,-1) if cut<=b else [0]):
            off=i*(len(p)-cut)
            # A cut inside G can reuse the sample in the original G.
            w=next(w for w in folds(u,keep=active)
                   if w.e==e+off and w.b==b+off and w.f==f and w.d==d)
            assert w.verify(u,1,context=False)
            u=w.result
        assert u==expand(q,k)
        return True


def folds(p:Row,*,keep=None):
    """The support J is nonempty. Retain B,X only if there is no J-edge in X."""
    n=len(p)
    if n<7:return
    for e in range(7,n+1):
        x=p[e-1]
        m=control(x)
        if m<4:continue
        a=x[m-1]
        for c in sorted(set(x[:m-1])):
            if not a<c<=e-5:continue
            f=x.index(c)+1
            d=f-2+x.count(c)
            if not 2<=f<=d or d+1>=m:continue
            for b in range(c+3,min(e-2,x[f-2])+1):
                y=p[b-1]
                if y[f-1:d]!=(c,)*(d-f+1):continue
                if any(t and t not in chain(p,c,i) for i,t in enumerate(y[d:],d)):continue
                if any(v[0]<b or any(c<=t<b for t in v) for v in p[b:e-1]):continue
                if any(b not in chain(p,e,j) for j in range(f-1)):continue
                if any(b<t<e or t==b and j>f for v in p[e:] for j,t in enumerate(v,1)):
                    continue
                active=any(e in v for v in p[e:]) if keep is None else keep
                if active and x[:f-1]!=(b,)*(f-1):continue
                if not active and any(e in v for v in p[e:]):continue
                s=next((i for i in range(c+1,2*b-e+1)
                         if p[i-1:i-1+e-b]==sample(p,c,b,e,f,i)),0)
                if not s:continue
                if active:
                    q=p[:b]+relative(p[e-1:],e,b+1)
                else:
                    q=p[:b-1]+(y[:f-1]+x[f-1:],)+relative(p[e:],e+1,b+1)
                if natural(depths(q))!=q:continue
                yield DeepFold(a,c,b,e,d,f,s,active,q)
