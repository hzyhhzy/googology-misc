"""Upper and lower bounds for a last step increasing the first colour.

Use a weight below Y for lower bounds and the endpoint Y for a safe
upper bound.  Free choices of tighter, proved cofinal formulas are
discussed in free-squeeze.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import head,log_head,plus,times_power,next_epsilon
from free_activity import last
from free_bms import Row,expand,fmt,parse,validate
from free_frontier import diff
from free_threshold import Opened,opening,join,step
from parents import diagonal,standard


ONE=diagonal(2,1)


def tagged(p: Row,d: Row,omit_last=True):
    """Add one private letter after each packet. No references to tags."""
    z=opening(p,d)
    marks=set()
    addr=[0]
    out=[]
    edge=[0,0]
    for i in range(2,len(p)+1):
        for c in z.table[z.edge[i-1]:z.edge[i]]:
            out.append(tuple(addr[u] for u in c))
            addr.append(len(out))
        if p[i-1][1]==1 and (not omit_last or i<len(p)):
            out.append((0,0))
            marks.add(len(out))
        edge.append(len(out))
    return Opened(tuple(out),frozenset(marks),tuple(edge))


class Sample(NamedTuple):
    weight: Row
    c: Row | None
    d: Row | None
    z: Row | None


def sample(p: Row,d: Row,read):
    b=len(p)-1
    q=opening(p,d)
    c=join(q,b,read)
    z=join(q,b,read,total=True)
    r=join(tagged(p,d),b,read)
    return Sample(d,c,r,z)


class Bounds(NamedTuple):
    x: Row
    y: Row
    w: Row
    low: Row
    high: Row | None

    @property
    def answer(self):
        if self.high==self.low:return self.low


def bounds(n: Row,x: Row,y: Row,tag_floor: Row,size_ceiling: Row | None):
    """The user-supplied bounds are on the cofinal counts, not on logarithms."""
    if not n or not x or y<=x:raise ValueError("need positive n,x and y>x")
    w=diff(log_head(x),log_head(y))
    if not w or head(w)!=w:raise ValueError("non-principal step")
    low=times_power(n,max(w,tag_floor))
    upper=None if size_ceiling is None else times_power(n,size_ceiling)
    assert not upper or low<=upper,(n,x,y,w,tag_floor,size_ceiling)
    return Bounds(x,y,w,low,upper)


def endpoint(p: Row,n: Row,x: Row,y: Row,read,trial=ONE):
    if not p or len(p[0])!=2 or len(p)<2 or not x or x>=y or last(p)!=len(p):return
    if p[-1]==(1,0):
        return bounds(n,x,y,(),ONE)
    if not trial or not trial<y:raise ValueError("need a positive trial weight below Y")
    b=len(p)-1
    upper=join(opening(p,y),b,read,total=True)
    d=join(tagged(p,trial),b,read)
    return bounds(n,x,y,d or (),upper)


if __name__=='__main__':
    from argparse import ArgumentParser
    from free_projection import projection
    from free_solver import normalize,simple_red
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("columns",nargs="+")
    parser.add_argument("--trial",default='00')
    a=parser.parse_args()
    p=parse(' '.join(a.columns))
    validate(p)
    if len(p)<2 or len(p[0])!=2 or last(p)!=len(p):
        parser.error('need an active last step in a two-row table')
    v=normalize(p[:-1])
    x=simple_red(p[:-1],v.answer) if v else None
    q=step(p,x,projection)
    y=q.answer if q else None
    if not y and (u:=normalize(p)):
        y=simple_red(p,u.answer)
    if not x or not y:
        print('UNKNOWN first colour')
    else:
        r=endpoint(p,v.answer,x,y,projection,parse(a.trial))
        print('X',fmt(y),'w',fmt(r.w))
        if r.answer:print('N',fmt(r.answer))
        else:print('lower',fmt(r.low),'upper',fmt(r.high) if r.high else 'UNKNOWN')
