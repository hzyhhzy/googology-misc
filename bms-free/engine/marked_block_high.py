"""A private copy of an interval for incoming edges at a chosen row s.

No assumption about nearest parents or standardness. The strict interior
of the interval has no later references. See marked-block-high.zh-CN.md.
"""
from __future__ import annotations

from typing import NamedTuple

from parents import Row, chain, control, covers, expand, relative, validate
from marked_block import sealed, duplicate
from marked_spans import bridge, connected, fence, repeat, spans


class Copy(NamedTuple):
    b:int
    e:int
    s:int
    v:int
    t:int
    l:int
    keep:int
    result:Row

    def verify(self,p:Row,k:int=1):
        b,e,s,v,t,l,keep,q=self
        n=len(p)
        d=e-b+1
        assert self==isolate(p,b,e,s)
        validate(q)
        assert p[v-1][s-1]==b and connected(p,t,l)
        assert sealed(p,b,l,s-1)
        if s==2:assert duplicate(p,b,e).result==q
        if b==e:assert fence(p,b,s).result==q
        if keep:
            w=l-b
            ids=(*range(1,b),*(e+1+i*(w+d)+j for i in range(k+1) for j in range(w)))
            assert covers(expand(p[:l],k),expand(q[:l+d],k),ids)
        else:
            assert covers(p[:l],q[:l+d],(*range(1,b),*range(e+1,l+d+1)))
        m=control(p[-1])
        u=p[-1][m-1] if m else n
        target=expand(q,k)
        if l<n:
            z=expand(p,k)
            assert u<=b or u>l
            for i in range(k if u<=b else 0,-1,-1):
                off=i*(n-u)
                op=isolate(z,b+off,e+off,s)
                assert op
                z=op.result
            assert z==target
        elif u==b and m>=s:
            big=expand(p,k+1)
            assert covers(target,big,(*range(1,e+1),*range(n,len(big)+1)))
        elif u>b:
            assert u>e
            r=expand(p,k)
            big=expand(p,k+1)
            if u<=v:
                w=v+(k+1)*(n-u)
            else:
                h=bridge(p,t,u,k)
                big=repeat(big,t,len(r),h)
                w=len(r)+1+v-t
            seed=r+((b,)*s+(0,)*(len(p[0])-s),)
            assert covers(seed,big,(*range(1,len(r)+1),w))
            upper=expand(seed,1)
            assert covers(target,upper,(*range(1,e+1),
                                        *range(len(r)+1,len(upper)+1)))
        else:
            assert u<b or keep==m
            z=expand(p,k+1)
            for i in range(k,-1,-1):
                off=i*(n-u)
                op=isolate(z,b+off,e+off,s)
                assert op and not op.keep
                z=op.result
            assert z[:len(target)]==target
        return True


def isolate(p:Row,b:int,e:int,s:int) -> Copy|None:
    if not 1<=b<=e<len(p) or not 2<=s<=len(p[0]) or not sealed(p,b,e):
        return
    v=next((i for i in range(len(p),e,-1) if p[i-1][s-1]==b),None)
    if not v:return
    t,l=next((x,y) for x,y in spans(p,e) if x<=v<=y)
    head=(b,)*(s-1)+p[b-1][s-1:]
    m=control(p[l-1])
    keep=m if 0<m<s and p[l-1][m-1]==b else 0
    d=e-b+1
    out=p[:e]+(head,)+relative(p[b:e],b,e+1)+tuple(
        tuple(y+d if y>e or y==b and i<=l and not (i==l and j==keep) else y
              for j,y in enumerate(c,1))
        for i,c in enumerate(p[e:],e+1))
    return Copy(b,e,s,v,t,l,keep,out)


def add(p:Row,b:int,e:int,s:int,*,check:int|None=None):
    """A later s-edge permits a new (b^(s-1),0,...) after e."""
    if not 1<=b<=e<len(p) or not 2<=s<=len(p[0]) or not sealed(p,b,e):
        return
    v=next((i for i in range(e+1,len(p)+1) if p[i-1][s-1]==b),None)
    if not v:return
    h=(b,)*(s-1)+(0,)*(len(p[0])-s+1)
    q=p[:e]+(h,)+relative(p[e:],e+1,e+2)
    if check is None:return q
    validate(p)
    validate(q)
    k=check
    n=len(p)
    assert covers(p,q,(*range(1,e+1),*range(e+2,n+2)))
    m=control(p[-1])
    u=p[-1][m-1] if m else n
    target=expand(q,k)
    if v==n and m==s:
        assert u==b and all(b not in c[s-1:] for c in p[e:-1])
        whole=expand(p,2*k+1)
        w=n-b
        ids=list(range(1,b))
        for j in range(k+1):
            low=b+2*j*w
            ids.extend(range(low,low+e-b+1))
            ids.append(low+w)
            ids.extend(range(low+w+e-b+1,low+2*w))
        assert covers(target,whole,ids)
    else:
        assert u<=b or u>e
        z=expand(p,k+int(v==n))
        for j in range(k if u<=b else 0,-1,-1):
            off=j*(n-u)
            z=add(z,b+off,e+off,s)
            assert z
        assert z[:len(target)]==target
    return q
