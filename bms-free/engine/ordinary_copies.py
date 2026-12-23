"""Arbitrary-height return by explicit descents. See ordinary-copies.zh-CN.md.

All tables are ordinary parent addresses. No intermediate standard form
or guessed order type is needed in this module.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, expand, covers, natural, depths, chain, validate, relative
from ordinary_siblings import reaches
from ordinary_repeat import same, repeat


def retreat(z: Row,i: int,goal):
    """Truncate and retreat in the last column. Copy once at the chosen point."""
    t=z[:i-1]+(goal,)
    assert z[:i]==t or reaches(z[:i],t,verify=True)
    return expand(t,1)


class Copies(NamedTuple):
    p:Row
    a:int
    d:int
    f:int
    m:int
    stem:Row
    result:Row
    project:bool=True

    def upper(self,k: int):
        p,a,d,f,m,s,q,project=self
        n=len(p)-a
        jlen=n-1-project
        h=len(p[0])
        anchor=a
        im=list(range(1,a))
        if m==f:
            gap=n-1
            hi=expand(q,2*k+2)
            for t in range(k+1):
                im.append(anchor)
                count=2*(k-t)+2
                b=anchor+count*gap+1
                hi=retreat(hi,b,same(anchor,d+1,h))
                im.extend(range(b,b+jlen+1))
                anchor=b+jlen+1
        elif m<=d:
            hi=q
            im.extend((a,*range(len(s)+1,len(q)+1)))
        elif m==d+1:
            gap=len(s)-a+1
            hi=expand(q,2*k+1)
            for t in range(k+1):
                im.append(anchor)
                count=1 if f==1 else 2*(k-t)+1
                b=anchor+count*gap
                im.extend(range(b,b+jlen+1))
                if t==k:
                    break
                if f==1:
                    # Use the next unused complete copy, skipping a low head.
                    anchor=b+gap
                else:
                    z=b+jlen+1
                    hi=retreat(hi,z,hi[z-1][:f-1]+same(anchor+gap,1,h-f+1))
                    anchor=z
        else:
            hi=expand(q,2*k+2)
            anchor=len(q)-1
            for t in range(k+1):
                im.append(anchor)
                count=2*(k-t)+2
                b=anchor+count
                hi=retreat(hi,b,hi[b-1][:d]+same(a,1,h-d))
                im.extend(range(b+int(not project),b+jlen+1))
                if t==k:
                    break
                z=b+jlen+1
                hi=retreat(hi,z,hi[z-1][:f-1]+same(anchor+1,1,h-f+1))
                anchor=z
        return hi,tuple(im)

    def lower(self,k: int):
        p,a,d,f,m,s,q,project=self
        h=len(p[0])
        n=len(p)-a
        if m==f:
            im=tuple(range(1,a))+tuple(a+j*n+t for j in range(k+1)
                                       for t in range(1,n))
            return expand(p,k),im
        w=expand(p,k+1)
        if f==1 and m==d+1:
            # The next stem has only d incoming rows. Each B can be projected.
            assert all(w[a+j*n-1][d:]==p[a-1][d:] for j in range(k+2))
            v=expand(q,k)
            return v,tuple(range(1,len(v)+1))
        if m>d+1:
            if f>1:
                z=repeat(w,a+1,a+n)
                front=p[:-1]+(p[-1][:f]+(0,)*(h-f),)
                start=2
            else:
                z=w
                front=p[:-1]
                start=1
            v=(a,)*(d+1)+p[a-1][d+1:]
            lo=front+(v,)+tuple((len(front)+1+i,)*(m-1)+p[a-1][m-1:]
                                for i in range(k))
            pos=tuple(range(1,len(front)+1))+tuple(a+n*(i+start) for i in range(k+1))
            assert covers(lo,z,pos)
            if not project:
                assert lo==expand(q,k)
            else:
                assert len(front)==len(s)+1
                assert lo[len(front):]==relative(expand(q,k)[len(s):],len(s)+1,len(front)+1)
            return expand(q,k),tuple(range(1,len(expand(q,k))+1))
        for t in range(k,-1,-1):
            b=a+t*n
            u=repeat(w,b+1,b+n)
            z=u[:b+n-1]+(u[b+n-1][:f]+(0,)*(h-f),)+u[b+n:]
            assert covers(z,u,range(1,len(z)+1))
            assert not any(b<y<=b+n or y==b and i>d+1
                           for c in z[b+n:] for i,y in enumerate(c,1))
            assert z[b]==(b,)*d+s[a-1][d:]
            assert z[b+1:b+n]==relative(p[a+1:-1]+(p[-1][:f]+(0,)*(h-f),),a,b)
            w=z[:b-1]+(z[b-1][:d]+s[a-1][d:],)+relative(s[a:],a,b)+relative(z[b+n:],b+n+1,b+n)
        full=n+len(s)-a
        rlen=full if m<=d else len(s)-a+1
        return w,tuple(range(1,a))+tuple(a+t*full+j for t in range(k+1) for j in range(rlen))

    def verify(self,k=2):
        p,a,d,f,m,s,q,project=self
        assert natural(depths(p))==p and natural(depths(q))==q
        hi,im=self.upper(k)
        source=p if f<m<=d else expand(p,k)
        assert covers(source,hi,im),(source,hi,im)
        lo,im=self.lower(k)
        assert covers(expand(q,k),lo,im)
        return True


def projected(p: Row):
    """A low head plus an arbitrary forest not directly referring to A."""
    if len(p)<3:
        return None
    h=len(p[0])
    m=control(p[-1])
    if m<2:
        return None
    a=p[-1][m-1]
    if a+2>len(p):
        return None
    f=p[-1].index(a)+1
    d=p[a].count(a)
    if not 1<=d<h or p[a][:d]!=(a,)*d or f>d:
        return None
    top=p[a-1][:d]+p[a][d:]
    if top[:d+1]!=p[a-1][:d+1] or any(y and top[j]!=y for j,y in enumerate(p[a-1])):
        return None
    if any(c[0]<=a or a in c for c in p[a+1:-1]):
        return None
    if f==1 and m<=d:
        return None
    if m==f:
        if p[-1][0]==a+1:
            return None
        last=next(c for c in reversed(p[a+1:-1]) if c[0]==a+1)
        if last[d]!=a+1:
            return None
    s=p[:a-1]+(top,)+relative(p[a+1:-1],a+1,a)
    if f>1:
        s+=(tuple(y-1 for y in p[-1][:f-1])+(a,)+(0,)*(h-f),)
    if m==f:
        q=s
    elif m<=d:
        q=s+relative(p[a:],a+1,len(s)+1)
    elif m==d+1:
        q=s+(same(a,m,h),)
    else:
        q=s+((a,)*(d+1)+p[a-1][d+1:],same(len(s)+1,m,h))
    if q!=p and natural(depths(q))==q:
        return Copies(p,a,d,f,m,s,q)


def direct(p: Row):
    """Insert a head before [A]_m when earlier incoming rows are below m-1."""
    if len(p)<3:
        return
    h=len(p[0])
    m=control(p[-1])
    a=p[-1][0]
    if m<3 or p[-1]!=same(a,m,h) or a+1==len(p):
        return
    floor=max((i for c in p[a:-1] for i,y in enumerate(c,1) if y==a),default=1)
    for d in range(m-2,floor-1,-1):
        q=p[:-1]+((a,)*(d+1)+p[a-1][d+1:],same(len(p),m,h))
        if natural(depths(q))==q:
            yield Copies(p,a,d,1,m,p[:-1],q,False)

class InContext(NamedTuple):
    step:Copies
    result:Row

    def verify(self,p: Row,k=2):
        w,q=self
        e=len(w.p)
        a=w.a
        assert p[:e]==w.p and w.verify(k)
        assert not any(a<y<=e or y==a and i>w.d+1
                       for c in p[e:] for i,y in enumerate(c,1))
        assert q==w.result+relative(p[e:],e+1,len(w.result)+1)
        m=control(p[-1])
        if not m or k==0:
            assert p[:-1][:e]==w.p and q[:-1][:len(w.result)]==w.result
            return True
        u=p[-1][m-1]
        # Check directly that each retained copy is a new instance of (1)
        # or (2), allowing the prefix at A to change after a cut at A.
        full=expand(p,k)
        out=expand(q,k)
        delta=len(w.result)-e
        for j in range(k,-1,-1) if u<=a else [0]:
            start=j*(len(p)-u)
            local=full[:e+start]
            if w.project:
                sub=projected(local)
            else:
                sub=next(t for t in direct(local) if t.d==w.d)
            assert sub and sub.a==a+start and sub.verify(1)
            full=sub.result+relative(full[e+start:],e+start+1,e+start+delta+1)
        assert out==full
        return True


def contexts(p: Row,*,grow=False):
    """Use (1) with trailing columns whose references stay low or outside."""
    for e in range(len(p)-1,2,-1):
        w=projected(p[:e])
        if not w:
            continue
        a=w.a
        if any(a<y<=e or y==a and i>w.d+1
               for c in p[e:] for i,y in enumerate(c,1)):
            continue
        q=w.result+relative(p[e:],e+1,len(w.result)+1)
        if (len(q)>len(p) or len(q)==len(p) and q<p)!=grow:
            continue
        if natural(depths(q))==q:
            yield InContext(w,q)
