"""Carry an external tail through a genuine ordinary descent.

At the first root, add its old context. At selected later positions add
just its high parent pointers. Selection uses row ancestors and the size
in lexicographic order of the entire child forest. All data are addresses.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, chain, covers, depths, expand, natural, validate
from ordinary_order import ends


def matches(p: Row,x: int,stop: int,pattern: Row):
    # The pattern uses 1 for its root, 0 for absence of a parent.
    for c,target in zip(p[x:min(stop,x+len(pattern))],pattern):
        for y,z in zip(c,target):
            if z==0:
                if y:
                    return True
            elif y!=z+x-1:
                return y>z+x-1
    return stop>=x+len(pattern)


def local(w: Row,a: int):
    """Place a block with abstract root 1 at existing address a."""
    return tuple(tuple(y+a-1 if y else 0 for y in c) for c in w)


class Inheritance(NamedTuple):
    d:int
    pattern:Row
    low:int=0
    v:int=0
    span:int=0

    def marked(self,p: Row):
        d,j,low,v,s=self
        stop=ends(p)
        hit={1}
        extra={v} if v else set()
        for x in range(2,len(p)+1):
            c=control(p[x-1])
            if c in (d,low) and c and matches(p,x,stop[x],j):
                y=x
                while p[y-1][c-1]:
                    y=p[y-1][c-1]
                if y in hit:
                    hit.add(x)
            if (v and x>v and c==s and stop[x]>x and
                    v in chain(p,x,s-1)):
                extra.add(x)
        return hit|extra

    def apply(self,p: Row,base: Row):
        old=base[-1]
        active=self.marked(p)
        out=list(base)
        for x,c in enumerate(local(p[1:],len(base)),2):
            if x in active:
                r=control(c)
                c=c[:r]+old[r:]
            out.append(c)
        return tuple(out)

    def step(self,p: Row,base: Row,k: int):
        """Check the one-step inequality with all common addresses aligned."""
        if len(p)<=max(1,self.v) or not self.pattern:
            raise ValueError('need a nonempty test pattern and an unfixed terminal')
        if self.v:
            assert self.span>=self.d+1
            assert p[self.v-1]==(1,)*(self.d+1)+(0,)*(len(p[0])-self.d-1)
        assert natural(depths(p))==p
        y=expand(p,k)
        w=self.apply(p,base)
        z=self.apply(y,base)
        v=expand(w,k)
        validate(w)
        validate(z)
        assert len(z)==len(v) and covers(z,v,range(1,len(z)+1)),(self,p,base,k,z,v)
        return True

from ordinary_return import Return,recognize
from ordinary_repeat import repeat,same
from parents import standard


class Elevated(NamedTuple):
    p:Row
    base:Row
    rule:Return
    result:Row

    def lift(self):
        _,d,f,m,s,q=self.rule
        pattern=s[1:-1]
        if m>d+1:
            return Inheritance(d,pattern,0,len(q)-1,m-1)
        return Inheritance(d,pattern,f-1 if m==f else 0)

    def upper(self,k):
        p,base,r,q=self
        a=len(base)
        t,im=r.upper(k)
        if r.f<r.m<=r.d:
            return q,tuple(range(1,a))+tuple(i+a-1 for i in im)
        lift=self.lift()
        assert lift.apply(r.result,base)==q
        assert standard(t) and t<r.result
        return lift.apply(t,base),tuple(range(1,a))+tuple(i+a-1 for i in im)

    def lower(self,k):
        p,base,r,q=self
        _,d,f,m,s,_=r
        a=len(base)
        n=len(p)-a
        h=len(p[0])
        if m==f:
            im=tuple(range(1,a))+tuple(a+j*n+t for j in range(k+1)
                                       for t in range(1,n))
            return expand(p,k),im
        w=expand(p,k+1)
        if m>d+1:
            z=repeat(w,a+1,a+n)
            # First lower the inserted last column, then use one seam per copy.
            last=p[-1][:f]+(0,)*(h-f)
            v=(a,)*(d+1)+base[-1][d+1:]
            lo=p[:-1]+(last,v)+tuple((len(p)+1+i,)*(m-1)+base[-1][m-1:] for i in range(k))
            pos=tuple(range(1,len(p)+1))+tuple(a+n*(i+2) for i in range(k+1))
            assert covers(lo,z,pos)
            assert lo[len(p)][d+1:]==p[a-1][d+1:]
            y=expand(q,k)
            assert y[:len(p)-1]==base+local(s[1:],a)
            assert lo[len(p):]==tuple(tuple(y+int(y>=len(p)) for y in c)
                                      for c in y[len(p)-1:])
            return y,tuple(range(1,len(y)+1))
        for j in range(k,-1,-1):
            b=a+j*n
            u=repeat(w,b+1,b+n)
            z=u[:b+n-1]+(u[b+n-1][:f]+(0,)*(h-f),)+u[b+n:]
            assert covers(z,u,range(1,len(z)+1))
            assert not any(b<y<=b+n or y==b and i>d+1
                           for c in z[b+n:] for i,y in enumerate(c,1))
            assert z[b]==(b,)*d+z[b-1][d:]
            assert z[b+1:b+n]==local(r.p[2:-1]+(r.p[-1][:f]+(0,)*(h-f),),b)
            w=z[:b]+local(s[1:],b)+tuple(tuple(y-int(y>b+n) for y in c)
                                         for c in z[b+n:])
        full=n+len(s)-1
        rlen=full if m<=d else len(s)
        return w,tuple(range(1,a))+tuple(a+t*full+j for t in range(k+1) for j in range(rlen))

    def verify(self,k=2):
        p,base,r,q=self
        assert natural(depths(p))==p and natural(depths(q))==q
        assert standard(r.result)
        hi,im=self.upper(k)
        validate(hi)
        assert covers(p if r.f<r.m<=r.d else expand(p,k),hi,im)
        lo,im=self.lower(k)
        assert covers(expand(q,k),lo,im)
        return True


def elevated(p: Row):
    """Arbitrary old context at the cut and the same high tail at the next child."""
    if len(p)<4:
        return None
    h=len(p[0])
    m=control(p[-1])
    if not m:
        return None
    a=p[-1][m-1]
    if a+3>len(p):
        return None
    d=p[a].count(a)
    if not 2<=d<h or p[a]!=(a,)*d+p[a-1][d:]:
        return None
    if any(0<y<a for c in p[a+1:] for y in c):
        return None
    bare=((0,)*h,same(1,d,h))+tuple(tuple(y-a+1 if y else 0 for y in c)
                                     for c in p[a+1:])
    r=recognize(bare)
    if not r or natural(depths(bare))!=bare:
        return None
    base=p[:a]
    s=base+local(r.stem[1:],a)
    if m==r.f:
        q=s
    elif m<=d:
        q=s+tuple(tuple(y+len(s)-a if y>a else y for y in c) for c in p[a:])
    elif m==d+1:
        q=s+(same(a,m,h),)
    else:
        q=s+((a,)*(d+1)+base[-1][d+1:],same(len(s)+1,m,h))
    z=Elevated(p,base,r,q)
    if not r.f<m<=d:
        assert z.lift().apply(r.result,base)==q
    if natural(depths(q))==q:
        return z
    return None
