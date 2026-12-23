"""Arbitrary ordinary child forest with one return to the outer root.

Both the number of rows and the number of child columns are unrestricted.
The triangular upper table is only used in the proof and finite replay.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, expand, depths, natural, standard
from ordinary_order import canonical
from ordinary_repeat import same, attach_root, repeat
from ordinary_four import write


class Return(NamedTuple):
    p:Row
    d:int
    f:int
    m:int
    stem:Row
    result:Row

    def upper(self,k: int):
        p,d,f,m,s,q=self
        h=len(p[0])
        if f<m<=d:
            return q,(1,)+tuple(range(len(s)+1,len(q)+1))
        out=list(q[:-1]) if m>d+1 else [p[0]]
        im=[0]
        n=len(p)-1
        for j in range(k+1):
            a=len(out)
            im.append(a)
            count=2*(k-j)+1
            if m==f:
                write(out,expand(s,count),a)
                out.append(same(a,d,h))
            elif m==d+1:
                w=a
                for _ in range(count):
                    write(out,s,w)
                    out.append(same(w,d,h))
                    w=len(out)
            else:
                for _ in range(count):
                    out.append(same(len(out),m-1,h))
                out.append(same(len(out),d,h))
            im.append(len(out))
            for c in p[2:-1]:
                out.append(tuple(im[j*n+y] if y else 0 for y in c))
                im.append(len(out))
            if j<k:
                out.append(tuple(im[j*n+y] for y in p[-1][:m-1])+(0,)*(h-m+1))
        return tuple(out),tuple(im[1:])

    def lower(self,k: int):
        p,d,f,m,s,q=self
        h=len(p[0])
        n=len(p)-1
        if m==f:
            im=tuple(t*n+j for t in range(k+1) for j in range(2,n+1))
            return expand(p,k),im
        r=expand(p,k+1)
        if m>d+1:
            large=repeat(r,2,n+1)
            # Discard the original unneeded branches and weaken each subsequent seam.
            small=p[:-1]+(p[-1][:f]+(0,)*(h-f),same(1,d+1,h))
            small+=tuple(same(n+2+i,m-1,h) for i in range(k))
            positions=tuple(range(1,n+2))+tuple(1+n*(j+2) for j in range(k+1))
            assert covers(small,large,positions)
            t=s+(same(1,d+1,h),)+tuple(same(len(s)+1+i,m-1,h) for i in range(k))
            return t,tuple(range(1,len(t)+1))
        for j in range(k,-1,-1):
            a=1+j*n
            u=repeat(r,a+1,a+n)
            v=u[:a+n-1]+(u[a+n-1][:f]+(0,)*(h-f),)+u[a+n:]
            assert covers(v,u,range(1,len(v)+1))
            assert not any(a<y<=a+n or y==a and i>d+1
                 for c in v[a+n:] for i,y in enumerate(c,1))
            assert control(v[a-1])<=d
            dest=list(v[:a])
            write(dest,s,a)
            assert v[a:a+n]==tuple(tuple(y+a-1 if y else 0 for y in c)
                        for c in p[1:-1]+(p[-1][:f]+(0,)*(h-f),))
            r=tuple(dest)+tuple(tuple(y-len(p)+len(s) if y>a+n else y
                                      for y in c) for c in v[a+n:])
        full=n+len(s)-1
        rlen=full if m<=d else len(s)
        return r,tuple(t*full+j for t in range(k+1) for j in range(1,rlen+1))

    def verify(self,k=2):
        p,d,f,m,s,q=self
        assert standard(q) and canonical(q) and len(s)==len(p)-1
        hi,im=self.upper(k)
        if f<m<=d:
            assert hi==q and covers(p,q,im)
        else:
            assert hi<q and standard(hi) and canonical(hi)
            assert covers(expand(p,k),hi,im)
        lo,im=self.lower(k)
        assert covers(expand(q,k),lo,im)
        return True


def recognize(p: Row):
    if len(p)<4:
        return None
    h=len(p[0])
    d=control(p[1])
    m=control(p[-1])
    if not 2<=d<h or p[1]!=same(1,d,h):
        return None
    if not m or p[-1][m-1]!=1 or p[-1][0]<=2:
        return None
    f=p[-1].index(1)+1
    if not f<=d or any(1 in c or not c[0] for c in p[2:-1]):
        return None
    s=p[:1]+tuple(tuple(y-int(y>1) for y in c) for c in p[2:-1])
    s+=(tuple(y-1 for y in p[-1][:f-1])+(1,)+(0,)*(h-f),)
    if m==f:
        if any(c[0]==1 and control(c)<=d for c in s[1:]):
            return None
        q=s
    elif m<=d:
        q=attach_root(s,p[1:])
    else:
        q=s+(same(1,d+1,h),)
        if m>d+1:
            q+=(same(len(q),m,h),)
    if natural(depths(q))==q and canonical(q,check=False):
        return Return(p,d,f,m,s,q)

def windows(p: Row,*,active=False):
    """A copy at a non-root address. Optionally keep a live copy of the branch."""
    from interior import splice
    from ordinary_repeat import add_before
    h=len(p[0])
    for a in range(1,len(p)-2):
        d=control(p[a])
        if not 2<=d<h or p[a]!=same(a,d,h):
            continue
        if p[a+1][0]<=a or any(0<y<=a for y in p[a+1]):
            continue
        for e in range(a+3,len(p)+1):
            c=p[e-1]
            if c[0]<=a or any(0<y<a for y in c):
                break
            if a not in c:
                continue
            if a==1 and e==len(p):
                break
            local=((0,)*h,)+tuple(tuple(y-a+1 if y else 0 for y in u) for u in p[a:e])
            if natural(depths(local))!=local:
                break
            z=recognize(local)
            if z is None:
                break
            cap=d+1 if z.m>d else z.m
            if control(p[a-1])>=cap or any(a in col[cap:] for col in p[e:]):
                break
            if active:
                if e>=len(p) or p[e][0]<=a:
                    break
                w=add_before(p,a+1,e)
            else:
                if any(a<y<=e for row in p[e:] for y in row):
                    break
                w=p
            insert=tuple(tuple(y+a-1 if y else 0 for y in col) for col in z.result[1:])
            q=splice(w,a+1,e,insert)
            if natural(depths(q))==q:
                yield q
            break
