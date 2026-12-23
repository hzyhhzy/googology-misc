"""Extend a replacement prefix using a proper prefix of a connected interval.

All addresses are absolute, starting at one. See marked-batch.zh-CN.md.
No test involving an expansion index is needed to select a move.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import Row, chain, covers, relative, validate
from marked_spans import connected, repeat_check


def first_end(p:Row,t:int):
    """Last column of the first relative component at t, inclusive."""
    z=len(p)
    low=z
    for j in range(z,t,-1):
        b=p[j-1][0]
        if b>=t:low=min(low,b)
        if low>=j:z=j-1
    return z


class Extension(NamedTuple):
    a:int
    s:int
    t:int
    v:int
    l:int
    q:Row
    result:Row

    @property
    def last(self):
        return self.v+len(self.q)-self.a

    def verify(self,p:Row,k:int=1):
        a,s,t,v,l,q,result=self
        validate(p)
        validate(result)
        assert 1<=a<t<=v<=self.last<l<=len(p)
        assert q[:t-1]==p[:t-1] and len(q)>=t
        assert result==q+relative(p[t-1:],t,len(q)+1)
        assert not any(a<b<t or (a==b and r>s)
                       for c in p[t-1:] for r,b in enumerate(c,1))
        assert connected(p,t,l) and repeat_check(p,t,self.last,l,k)
        assert all(a in chain(p,v,r) for r in range(s-1))
        assert covers(q,p[:self.last],(*range(1,a),*range(v,self.last+1)))
        return True


def extend(p:Row,a:int,s:int,t:int,v:int,*,check:int|None=None):
    """The suffix p[t-1:] will be left intact. Place the old a at witness v.

    Suffix references into [a,t) must use only a and only rows through s.
    Accept only a checked ancestor embedding.
    """
    x=v+t-1-a
    if not 1<=a<t<=v<=x or x+1>=len(p) or not 1<=s<=len(p[0]):return
    l=first_end(p,t)
    if l<=x+1 or p[x][0]<v:return
    if s>1 and a not in chain(p,v,s-2):return
    if any(a<b<t or (b==a and r>s) for c in p[t-1:] for r,b in enumerate(c,1)):return
    q=list(p[:t-1])
    for c in p[x:l-1]:
        if c[0]<v:break
        r=next((r for r,b in enumerate(c) if a<=b<v),len(c))
        q.append(tuple(b-v+a if b>=v else b for b in c[:r])+(0,)*(len(c)-r))
        if r<len(c):break
    q=tuple(q)
    z=v+len(q)-a
    if not covers(q,p[:z],(*range(1,a),*range(v,z+1))):return
    try:
        validate(q)
    except ValueError:
        return
    result=q+relative(p[t-1:],t,len(q)+1)
    op=Extension(a,s,t,v,l,q,result)
    if check is not None:assert op.verify(p,check)
    return op


def projected(front,op,*,check:int|None=None):
    """A verified ordinary-front move followed by one extension."""
    kind=front.kind
    if kind not in ('active','sibling-active','sibling-fence','fence'):return
    guard=kind.endswith('fence')
    t=len(front.q)+1
    v=op.v+(t-front.t)+int(guard)
    return extend(front.result,op.a,op.s,t,v,check=check)
