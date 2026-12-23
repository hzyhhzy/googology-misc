"""A return with later references to its low head, ordinary absolute addresses.

No standardness hypothesis is needed. Replaying a copy at an earlier
row-f ancestor supplies the entire context of the next segment.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, chain, control, expand, covers, depths, natural, validate
from ordinary_siblings import reaches
from ordinary_repeat import same, repeat
from ordinary_inherit import local
from ordinary_return import Return
from surgery import split_at


def place(p: Row,old: int,new: int):
    """All nonzero addresses in p are at least old."""
    return tuple(tuple(y-old+new if y else 0 for y in c) for c in p)


class Fold(NamedTuple):
    a:int
    b:int
    e:int
    f:int
    first:int
    result:Row

    def padded(self,p: Row):
        """If there was no earlier sample, insert J(A) Z(A) before B."""
        a,b,e,f,first,q=self
        if first:
            return p,b,e,first
        h=len(p[0])
        sample=q[a:e-1]
        shifted=tuple(tuple(y+len(sample) if y>=b else y for y in col)
                      for col in p[b-1:])
        return p[:a]+sample+shifted,b+len(sample),e+len(sample),a+1

    def upper(self,p: Row,k: int):
        """An actual descent on the right followed by a single cover, W empty."""
        a,_,_,f,_,q=self
        z,b,e,r=self.padded(p)
        h=len(p[0])
        g=b-a
        size=e-b-1
        v=expand(q[:b],2*k+1)
        anchor=a
        im=list(range(1,a))
        for t in range(k+1):
            count=2*(k-t)+1
            w=anchor+g*count
            head=w+r-a
            im.extend(range(anchor,anchor+g))
            im.append(w)
            im.extend(range(head,head+size))
            if t==k:
                break
            gate=head+size
            cur=v[:gate]
            leaf=cur[-1]
            assert control(leaf)==f and leaf[f-1]==w
            y=cur[:-1]+(leaf[:f-1]+(anchor+g,)+(0,)*(h-f),)
            assert reaches(cur,y,verify=True)
            v=expand(y,1)
            anchor=gate
        assert covers(expand(z[:e],k),v,im)
        return v,tuple(im)

    def lower(self,p: Row):
        """On the padded input weaken J X to one leaf and merge with B."""
        a,b,e,f,_,q=self
        z,b,e,_=self.padded(p)
        w=split_at(q,b,f-1,retain=control(z[b-1]))
        assert w
        im=tuple(range(1,b+1))+tuple(range(e,len(z)+1))
        assert covers(w,z,im)
        return w,im

    def verify(self,p: Row,k=2):
        a,b,e,f,first,q=self
        assert natural(depths(q))==q
        z,c,t,_=self.padded(p)
        if not first:
            d=control(p[b-1])
            assert a+1==b and p[b-1]==same(a,d,len(p[0]))
            assert covers(p,z,tuple(range(1,a+1))+tuple(range(c,len(z)+1)))
            if e<len(p) and p[e][0]>=b:
                u=repeat(p,b,e)
                low=u[:e-1]+(u[e-1][:f]+(0,)*(len(p[0])-f),)+u[e:]
                assert covers(low,u,range(1,len(u)+1))
                assert covers(expand(z[:c-1],k),expand(low[:e],k),
                    tuple(range(1,a))+tuple(j*(e-a)+i for j in range(k+1)
                                              for i in range(b,e)))
                assert not any(a<y<=e or y==a and i>d+1
                               for col in low[e:] for i,y in enumerate(col,1))
            else:
                # Isolated sample. The lower construction is the d+1 return.
                h=len(p[0])
                src=((0,)*h,)+place(p[a:e],a,1)
                dest=((0,)*h,)+place(q[a:c],a,1)
                rule=Return(src,d,f,d+1,dest[:-1],dest)
                lo,im=rule.lower(k)
                assert covers(expand(dest,k),lo,im)
        self.upper(p,k)
        self.lower(p)
        return True


def folds(p: Row):
    """Find a sample J(A) Z(A) in the old context or obtain it by projection."""
    n=len(p)
    if n<4:
        return
    h=len(p[0])
    for e in range(4,n+1):
        x=p[e-1]
        d=control(x)-1
        if d<2:
            continue
        a=x[d]
        f=x.index(a)+1
        if not 2<=f<=d or a+3>e:
            continue
        for b in range(a+1,min(x[0],e-1)):
            c=p[b-1]
            if (control(c)!=d or c[f-1:d]!=(a,)*(d+1-f) or
                    any(y<b for y in x[:f-1])):
                continue
            if any(not col[0] or any(0<y<b for y in col) for col in p[b:e-1]):
                continue
            if any(b<y<=e or y==b and i>f for col in p[e:]
                   for i,y in enumerate(col,1)):
                continue
            high=c[:d]+(a,)+(0,)*(h-d-1)
            rest=tuple(tuple(y-(e-b) if y>e else y for y in col) for col in p[e:])
            size=e-b-1
            def sample(start):
                def at(y):
                    return a if y==b else y+start-b-1 if y else 0
                w=tuple(tuple(at(y) for y in col) for col in p[b:e-1])
                return w+(tuple(at(y) for y in x[:f-1])+(a,)+(0,)*(h-f),)
            if a+1==b:
                if control(p[a-1])>d or any(a in col[d+1:] for col in p[e:]):
                    continue
                if e<n and p[e][0]<b and any(b in col for col in p[e:]):
                    continue
                # Sample length equals the number of removed columns.
                q=p[:a]+sample(b)+(high,)+tuple(tuple(e if y==b else y for y in col)
                                               for col in p[e:])
                if natural(depths(q))==q:
                    yield Fold(a,b,e,f,0,q)
                continue
            if b-a<=size+1:
                continue
            for r in range(a+1,b-size):
                if p[r-1:r+size]!=sample(r):
                    continue
                q=p[:b-1]+(high,)+rest
                if natural(depths(q))==q:
                    yield Fold(a,b,e,f,r,q)
                break
