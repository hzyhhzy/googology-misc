"""Insert a second copy of a terminal interval after reaching its opening.

For both marked and ordinary parent addresses. Candidate selection filters
for ordinary outputs. See ordinary-double.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, expand, lower, covers, depths, natural, validate
from ordinary_repeat import same
from ordinary_siblings import reaches
from ordinary_copies import relative


def duplicate(p:Row,b:int,s:int):
    n=len(p)
    x=p[-1]
    m=control(x)
    a=x[m-1]
    # The final control keeps the old copy when a=b.
    end=relative(p[-1:],b,n)[0]
    if a==b:end=end[:m-1]+x[m-1:]
    return p[:-1]+((b,)*s+p[b-1][s:],)+relative(p[b:-1],b,n)+(end,)


class Double(NamedTuple):
    b:int
    s:int
    result:Row

    def check(self,p:Row):
        b,s,q=self
        n=len(p)
        m=control(p[-1])
        assert m and 1<=b<n and 0<=s<len(p[0])
        a=p[-1][m-1]
        assert a!=b or m<=s+1
        target=p[:-1]+(same(b,s+1,len(p[0])),)
        assert lower(p)==target or reaches(lower(p),target,verify=True)
        assert q==duplicate(p,b,s)
        validate(q)
        return True

    def replay(self,p:Row,k=2):
        """Show both comparisons, replaying all literal descents for this k."""
        assert self.check(p) and k>=0
        b,s,q=self
        n=len(p)
        h=len(p[0])
        m=control(p[-1])
        a=p[-1][m-1]
        g=n-a
        u=expand(q,k)
        first=tuple(range(1,b))
        if a!=b:
            assert covers(p,q,first+tuple(range(n,len(q)+1)))
        else:
            im=first+tuple(n+2*t*g+i for t in range(k+1) for i in range(g))
            assert covers(expand(p,k),u,im)
        if a>b:
            z=expand(p,k+1)
            i=n+k*g
            w=z[:i-1]+(same(b,s+1,h),)
            assert w==z[:i] or reaches(z[:i],w,verify=True)
            hi=expand(w,1)
            im=tuple(range(1,n))+tuple(range(i,len(hi)+1))
            assert covers(u,hi,im)
            return hi,im
        z=expand(p,2*k+1)
        start=a
        im=list(range(1,a))
        for t in range(k+1):
            blocks=2*(k-t)+1
            i=start+blocks*g
            at=start+b-a
            im.extend(range(start,start+g))
            w=z[:i-1]+(same(at,s+1,h),)
            assert w==z[:i] or reaches(z[:i],w,verify=True)
            z=expand(w,1)
            im.extend(range(i,i+n-b))
            start=i+n-b
        assert covers(u,z,im),(p,self,k,im,z)
        return z,tuple(im)

    def verify(self,p:Row,k=2):
        self.replay(p,k)
        return True


def doubles(p:Row,*,zero=False,include_same=False):
    """All feasible extra copies. The two switches are search preferences only."""
    n=len(p)
    if n<2:return
    h=len(p[0])
    m=control(p[-1])
    if not m:return
    a=p[-1][m-1]
    z=lower(p)
    x=z[-1]
    # A first-row ancestor shortens the column from which we next descend.
    b=x[0]
    while b:
        w=p[:-1]+(x,)
        for s in range(x.count(b)-1,int(not zero)-1,-1):
            if a==b and m>s+1:break
            goal=p[:-1]+(same(b,s+1,h),)
            if w!=goal and not reaches(w,goal):continue
            q=duplicate(p,b,s)
            if not include_same and q==p[:-1]+relative(p[b-1:],b,n):continue
            if natural(depths(q))==q:
                yield Double(b,s,q)
        x=p[b-1]
        b=x[0]


class Split(NamedTuple):
    part:Double
    at:int
    j:int
    retain:int
    t:int
    result:Row

    def backward(self,p:Row):
        from surgery import split_at
        w,e,j,d,t,q=self
        b=w.b
        z=split_at(q,b,j,retain=d)
        im=tuple(range(1,b+1))+(e,)+tuple(range(len(p),len(w.result)+1))
        return bool(z) and covers(z,w.result,im)

    def forward(self,p:Row):
        from periodic import Frame
        b=self.part.b
        q=self.result
        if p[-1][control(p[-1])-1]==b:
            return Frame(tuple(range(1,b)),tuple(range(b+1,len(q))),len(q)-b)
        return tuple(range(1,b))+tuple(range(b+1,len(q)+1))

    def check(self,p:Row):
        from periodic import Frame
        q=self.result
        pos=self.forward(p)
        return (natural(depths(q))==q and self.backward(p) and
                (pos.check(p,q) if isinstance(pos,Frame) else covers(p,q,pos)))

    def verify(self,p:Row,k=2):
        from periodic import Frame
        assert self.part.verify(p,k) and self.check(p)
        im=self.forward(p)
        if isinstance(im,Frame):
            assert covers(expand(p,k),expand(self.result,k),im.positions(k))
        return True


def splits(p:Row):
    """Use a second copy for one side and a split on the other."""
    from parents import chain
    if len(p)<4:return
    h=len(p[0])
    m=control(p[-1])
    if not m:return
    a=p[-1][m-1]
    seen=set()
    for w in doubles(p,zero=True,include_same=True):
        b,s,_=w
        if b==1:continue
        low=p[b-1]
        for e in range(b+1,len(p)):
            x=p[e-1]
            j=sum(y>=b for y in x)
            if not (0<j<=control(low) and low[j:]<x[j:] and b in chain(p,e,j-1)):
                continue
            high=low[:j]+x[j:]
            d=next(i for i in range(j,h) if low[i]!=x[i])
            for t in range(min(s,j+1),-1,-1):
                v=(b,)*t+low[t:]
                q=p[:b-1]+(high,v)+relative(p[b:],b,b+1)
                if a==b:q=q[:-1]+(q[-1][:m-1]+p[-1][m-1:],)
                if q in seen:continue
                z=Split(w,e,j,d,t,q)
                if z.check(p):
                    seen.add(q)
                    yield z
