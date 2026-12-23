"""An arbitrarily long string of projections with an explicit normal form.

Addresses start at 1.  See ordinary-ladder.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, depths, lower, natural, validate
from ordinary_order import canonical
from ordinary_copies import relative
from ordinary_promote import Transfer


class Ladder(NamedTuple):
    rows:tuple[int,...]
    tail:Row                  # includes its own zero root
    result:Row
    closed:bool               # constant heights and simple sufficient criterion

    def verify(self,p: Row,k=2):
        levels,y,q,closed=self
        current=p
        m=control(y[-1])
        for a in range(len(levels),0,-1):
            v=a+1
            e=a+len(y)
            part=current[:e] if e<len(current) else lower(current[:e])
            cert=Transfer(a,v,levels[a-1],e,part[a:],relative(y[1:],1,a),m)
            assert cert.check(current,k=k)
            new=cert.apply(current)
            assert covers(current,new,tuple(range(1,a+1))+tuple(range(a+len(y),len(new)+1)))
            current=new
        assert current==q
        if closed:assert canonical(q)
        return True


def ladders(p: Row):
    n=len(p)
    if n<4:return
    m=control(p[-1])
    if m<2:return
    v=p[-1][m-1]
    if not 1<v<n-1 or any(p[0]):return
    h=len(p[0])
    levels=[]
    for a in range(1,v):
        j=p[a].count(a)
        if j<m or p[a]!=(a,)*j+p[a-1][j:]:return
        levels.append(j)
    if any(c[0]<v or any(0<z<v for z in c) for c in p[v:]):return
    tail=(p[0],)+relative(p[v:],v,1)
    if not canonical(tail):return
    last=next(col for col in reversed(tail[1:]) if col[0]==1)
    closed=min(levels)==max(levels) and control(last)>levels[0]
    out=[]
    for col in p[:v]:
        out.append(tuple((y-1)*len(tail)+1 if y else 0 for y in col))
        out.extend(relative(tail[1:],1,len(out)))
    q=tuple(out)
    if natural(depths(q))!=q:return
    yield Ladder(tuple(levels),tail,q,closed)


def solve(p: Row):
    for z in ladders(p):
        if z.closed or canonical(z.result,check=False):
            return z.result
