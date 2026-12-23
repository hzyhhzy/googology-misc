"""Isolate references to high rows in an arbitrary ordinary address table.

See ordinary-separate.zh-CN.md. This preprocessing preserves the rank. It
does not by itself ensure standardness.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, depths, natural, expand, covers, chain
from ordinary_order import ends
from ordinary_repeat import same, repeat


def split(p:Row,a:int,l:int,s:int,exception:int):
    """Insert a new image of a. Only the last control can be left behind."""
    g=(a,)*(s-1)+p[a-1][s-1:]
    return p[:a]+(g,)+tuple(
        tuple(y+int(y>a or y==a and (i<l or i==l and j!=exception))
              for j,y in enumerate(c,1))
        for i,c in enumerate(p[a:],a+1))


def remove(p,a):
    return p[:a]+tuple(tuple(y-int(y>a) for y in c) for c in p[a+1:])


def inner(q:Row,a:int,s:int,x:int,b:int,k:int):
    """Q ends in the same child tree as b, cut inside that tree."""
    g=a+1
    assert q[g-1]==(a,)*(s-1)+q[a-1][s-1:]
    assert not any(a in c for c in q[g:])
    assert q[b-1][s-1]==g and g<x<=b<len(q)
    assert q[x-1][0]==g and ends(q)[x]==len(q)
    assert q[-1][control(q[-1])-1]>=x
    p=remove(q,a)
    n=max(1,k)
    r=expand(p,n)
    if control(p[-1])==1 and p[-1][0]==x-1:
        double=expand(p,2*n+1)
    else:
        double=repeat(expand(p,n+1),x-1,len(r))
    z=r+(same(a,s,len(q[0])),)
    im=tuple(range(1,len(r)+1))+(len(r)+1+b-x,)
    assert covers(z,double,im)
    upper=expand(z,1)
    assert upper[len(r)]==q[a]
    im=tuple(range(1,a+1))+tuple(range(len(r)+1,len(upper)+1))
    assert covers(expand(q,n),upper,im)
    return p


class Separation(NamedTuple):
    a:int
    s:int
    b:int
    x:int
    l:int
    exception:int
    result:Row

    def verify(self,p:Row,k=2):
        from ordinary_gap import erase_gap, check_erasure
        a,s,b,x,l,m,q=self
        assert k>=0 and self==at(p,a,s)
        assert natural(depths(p))==p and natural(depths(q))==q
        assert not any(a<y<=l or y==a and j>=s
                       for c in p[l:] for j,y in enumerate(c,1))
        assert remove(q,a)==p
        small=p[:l]
        big=q[:l+1]
        g=a+1
        assert not any(a in c for c in big[g:-1])
        if m:
            assert big[-1][m-1]==a and big[-1].count(a)==1
            step=len(small)-a
            im=tuple(range(1,a))+tuple(g+i*(step+1)+j
                                      for i in range(k+1) for j in range(step))
            assert covers(expand(small,k),expand(big,k),im)
        else:
            assert covers(small,big,tuple(range(1,a))+tuple(range(g,l+2)))
        u=big[-1][control(big[-1])-1]
        if u==g or b==l:
            assert check_erasure(big,a,g,k)
        elif u>g:
            assert small==inner(big,a,s,x+1,b+1,k)
        else:
            step=len(big)-u
            w=expand(big,k+1)
            v=g+(k+1)*step
            red=w[:v]+(same(v,s,len(p[0])),)
            assert red[:len(expand(big,k))]==expand(big,k)
            assert covers(red,w,tuple(range(1,v+1))+(b+1+(k+1)*step,))
            red=erase_gap(red,v-1,v)
            assert red
            for i in range(k,-1,-1):
                red=inner(red,a+step*i,s,x+1+step*i,b+1+step*i,1)
            im=tuple(range(1,len(red)))+(b+(k+1)*(len(small)-u),)
            assert covers(red,expand(small,k+1),im)
        # One simultaneous expansion of the common suffix if present.
        if l<len(p):
            m=control(p[-1])
            u=p[-1][m-1] if m else len(p)
            short=expand(p,k)
            big=expand(q,k)
            if u<=a:
                for i in range(k,-1,-1):
                    j=a+(len(q)-u)*i
                    assert big[j]==(j,)*(s-1)+big[j-1][s-1:]
                    big=remove(big,j)
            else:
                big=remove(big,a)
            assert short==big
        return True


def at(p:Row,a:int,s:int):
    """Use the last row-s edge into a, with no higher edge into a afterwards."""
    if not 1<=a<len(p) or not 2<=s<=len(p[0]):return
    b=next((i for i in range(len(p),a,-1) if p[i-1][s-1]==a),0)
    if not b:return
    x=b
    while p[x-1][0]>a:x=p[x-1][0]
    l=ends(p)[x]
    if any(a in c[s:] for c in p[l:]):return
    m=control(p[l-1])
    keep=m if m<s and p[l-1][m-1]==a else 0
    return Separation(a,s,b,x,l,keep,split(p,a,l,s,keep))


def stages(p:Row,first=3):
    if not p:return
    for a in range(len(p)-1,0,-1):
        j=max((r for c in p[a:] for r,y in enumerate(c,1) if y==a),default=0)
        for s in range(j,first-1,-1):
            op=at(p,a,s)
            assert op
            yield op
            p=op.result


def separated(p:Row,first=3):
    """Check the protected-parent property in the paper."""
    end=ends(p)
    for v in range(1,len(p)):
        s=max((j for c in p[v:] for j,y in enumerate(c,1) if y==v),default=0)
        if s<first:continue
        a=p[v-1][0]
        if not a or p[v-1]!=(a,)*(s-1)+p[a-1][s-1:]:return False
        for w in range(v+1,end[v]+1):
            for j,y in enumerate(p[w-1],1):
                if y==a and (w!=end[v] or j!=control(p[w-1]) or j>=s):
                    return False
    return True


def prepare(p:Row,*,first=3,trace=False,verify=False,k=2):
    if first<2:raise ValueError('the first separated row is at least two')
    n=len(p)
    h=len(p[0]) if p else 1
    for op in stages(p,first):
        if verify:assert op.verify(p,k)
        p=op.result
        if trace:
            from parents import fmt
            print('split',op[:-1],fmt(p))
    if verify:
        assert len(p)<=n+max(n-1,0)*max(h-first+1,0)
        assert separated(p,first)
    return p
