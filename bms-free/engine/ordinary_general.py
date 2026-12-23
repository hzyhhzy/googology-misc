"""Ordinary BM4, arbitrary finite height and length, absolute parent input.

The rewrite selects the first nonstandard prefix and compresses a periodic
portion there.  A protected column is introduced only if a surviving high
edge requires it.  No ordinal evaluator or enumeration of standards is used.
For normalization use ordinary_total.normalize. The unbounded fast route
here is for experiments. See ordinary-general.zh-CN.md for the proof of a step.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Column, Row, control, depths, diagonal, expand, fmt,
                     natural, relative, validate)
from ordinary_order import ends
from ordinary_separate import at as separate
from ordinary_separate import Separation


def merge(p:Row,cur:Column,want:Column):
    """Predecessors on two T-chains of their greatest common member."""
    high=low=None
    h=len(cur)
    for r in range(h):
        while cur[r]!=want[r]:
            if cur[r]>want[r]:
                high=cur[:r+1]+(0,)*(h-r-1)
                cur=cur[:r]+p[cur[r]-1][r:]
            else:
                low=want[:r+1]+(0,)*(h-r-1)
                want=want[:r]+p[want[r]-1][r:]
    return high,low


def locate(p:Row):
    """Return (position, critical column, last generator) or None."""
    if not p:return
    n=len(p)
    state=diagonal(len(p[0]),n)
    gate=None
    for i,col in enumerate(p):
        if col==state[i]:continue
        high,low=merge(p,state[i],col)
        if high:
            gate=p[:i]+(high,)
        if low:
            assert gate
            return i+1,low,gate
        width=i+1-high[control(high)-1]
        state=expand(gate,(n-i+width-1)//width,limit=n)


class Move(NamedTuple):
    x:int                     # first nonstandard prefix
    critical:Column           # the lowest nonstandard T-ancestor there
    gate:Row                  # G generates its T-predecessor
    a:int                     # cut of G
    s:int                     # row of this cut
    v:int                     # block head, or x in a head raise
    b:int                     # child of a containing x (s>1)
    cap:int                   # row at which to stop an escaping edge
    seam:bool                 # first descend the last column once
    active:bool               # retain a child containing the witness
    separation:Separation|None
    q:Row                     # front portion before retained material
    result:Row

    @property
    def kind(self):
        if self.s==1:return "sibling"
        if self.v==self.x:return "head"
        if self.q==self.gate:return "unroll"
        if self.cap:return "cap"
        if self.seam:return "return"
        return "body"

    @property
    def start(self):
        """First retained old position, ignoring any new separator."""
        if self.s==1:return self.v
        if self.separation:return self.a+1
        return self.b if self.active else self.x+1

    def labels(self,old):
        """Immutable labels (input position, level) on each output position."""
        if self.s==1:return old[:self.a-1]+old[self.v-1:]
        t=old[:self.a]+old[self.v:self.x]
        if self.separation:t+=((old[self.a-1][0],self.s),)
        return t+old[self.start-1:]

    def check(self,p:Row,k=1,*,fixed=False):
        from ordinary_general_check import verify
        return verify(p,self,k,fixed=fixed)


def external(p:Row,x:int,c:Column,a:int):
    """First lift of c on the way down that differs only before a."""
    if c[control(c)-1]>=a:return c
    e=next(r for r,y in enumerate(c) if y<a)
    u=p[x-1]
    for r in range(e+1):
        while u[r]>=(a if r==e else c[r]+1):
            u=u[:r]+p[u[r]-1][r:]
        assert r==e or u[r]==c[r]
    assert u>=c
    return u


def step(p:Row,*,fixed=False):
    """One rewrite on an ordinary parent table. Return None on standard input."""
    hit=locate(p)
    if hit is None:return
    return project_gate(p,hit,fixed=fixed)


def project_gate(p:Row,hit,*,fixed=False):
    """Projection formulas only. The caller supplies a justified generation."""
    x,c,g=hit
    s=control(g[-1])
    a=g[-1][s-1]
    w=len(g)-a
    d,t=divmod(x-a,w)
    m=control(c)
    v=a+d*w
    if not t and m==s:
        assert d>1
        v-=w
    assert v>a and (v<x or m>s)
    if s==1:
        assert p[x-1][0]>=v if v<x else p[x-1][0]==p[a-1][0]
        z=p[:a-1]+relative(p[v-1:],v,a)
        assert z>p
        return Move(x,c,g,a,s,v,0,0,False,False,None,p[:a-1],z)

    b=x
    while p[b-1][0]>a:b=p[b-1][0]
    assert p[b-1][0]==a and b<=v
    selected=external(p,x,c,a) if fixed and v<x else p[x-1]
    last=selected
    j=control(last)
    cap=0
    seam=False
    if v==x:
        # All skipped T-steps have control strictly above s.
        assert last[:s]==c[:s]
        q=p[:a-1]+(p[a-1][:s]+last[s:],)
    else:
        assert last[0]>=v
        cap=next((r for r,y in enumerate(last,1) if a<=y<v),0)
        if cap:
            assert 2<=cap<s
            seam=cap<j or last[cap-1]!=a
            last=last[:cap-1]+(a,)+(0,)*(len(c)-cap)
        elif last[j-1]==v and j<s:
            seam=True
        # With the exception of the final column this is already present.
        q=p[:a+x-v-1]+(tuple(y-(v-a) if y>=v else y for y in last),)
    assert q>=g and q>p[:len(q)]
    if fixed:assert not seam
    active=selected!=p[x-1] or seam or x<len(p) and p[x][0]>=b
    first=b if active else x+1
    split=None
    if any(a in col[s:] for col in p[first-1:]):
        if fixed:raise AssertionError('unprotected high edge')
        split=separate(p,a,s+1)
        assert split is not None
        # The front of the preserved material is the new separator itself.
        active=True
        z=q+relative(split.result[a:],a+1,len(q)+1)
    else:
        z=q+relative(p[first-1:],first,len(q)+1)
    return Move(x,c,g,a,s,v,b,cap,seam,active,split,q,z)


def check_labels(p:Row,labels):
    """Test the depth invariant, including the condition on later siblings."""
    assert len(p)==len(labels)
    end=ends(p)
    h=len(p[0]) if p else 1
    height=[0]
    seen=[0]*(len(p)+1)
    for i,c in enumerate(p,1):
        height.append(height[c[0]]+1)
        u,r=labels[i-1]
        if c[0]:
            assert labels[c[0]-1]<(u,r)
        if not r:continue
        assert 2<=r<h and c[0] and c[:r]==(c[0],)*r
        if i==end[i]:continue
        assert c[r]<c[0]
        for z in range(i+1,end[i]+1):
            for j,y in enumerate(p[z-1],1):
                if y==c[0]:
                    assert z==end[i] and j==control(p[z-1]),(i,z,j)
    for i in range(len(p),0,-1):
        c=p[i-1]
        for j,y in enumerate(c,1):
            if y:seen[y]=max(seen[y],j)
        a=c[0]
        if a and labels[i-1][0]==labels[a-1][0]:
            assert seen[a]<=labels[i-1][1],(a,i,seen[a],labels)
    return max(height)


def initialize(p):
    if p:
        validate(p)
        if natural(depths(p))!=p:
            raise ValueError("expected ordinary BM4 parent addresses")


def route(p:Row,*,check=False,k=1,limit=None,labels=False):
    initialize(p)
    tags=tuple((i,0) for i in range(1,len(p)+1))
    if check or labels:check_labels(p,tags)
    i=0
    while True:
        op=step(p)
        if op is None:return
        if limit is not None and i>=limit:
            raise RuntimeError(f"rewrite budget {limit} exceeded")
        if check:assert op.check(p,k)
        if check or labels:
            tags=op.labels(tags)
            check_labels(op.result,tags)
        yield op
        p=op.result
        i+=1


def normalize(p:Row,*,trace=False,check=False,k=1,limit=None,labels=False):
    """Convenience entry point. Hand over to the terminating algorithm."""
    from ordinary_total import normalize as solve
    return solve(p,trace=trace,check=check,k=k,limit=limit,labels=labels)


def fast_only(p:Row,*,trace=False,check=False,k=1,limit=None,labels=False):
    """Experimental unlimited fast route, without the reference fallback."""
    for op in route(p,check=check,k=k,limit=limit,labels=labels):
        p=op.result
        if trace:
            print(op.kind, "x",op.x,"a",op.a,"s",op.s,"v",op.v,
                  "guard" if op.separation else "active" if op.active else "closed",
                  "->",fmt(depths(p)))
    return p
