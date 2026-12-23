"""Lower rank after the first low return to 1 inside a two-row root.

See free-after-mark.zh-CN.md.  The lower calculation discards extra
high edges to 1.  The upper redirects them to the local root.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import times
from free_bms import Row,parse,fmt,validate
from free_box import bypass
from free_elevate import raise_seed
from free_fan import o
from free_open_high import difference
from free_pair import profile
from free_port import ONE,Answer,index,phi
from free_response import mark
from free_stratum import decode
from parents import standard


class Interval(NamedTuple):
    at: int
    lower: tuple
    upper: Row


@lru_cache(8192)
def count(t):
    return mark(t).formal if t!=ONE else ()


@lru_cache(8192)
def weight(t,r):
    """Increment of the uncorrected inner opening strictly after r."""
    v=difference(count(t[:r]),count(t))
    return decode(v) if o.level(v) else o.omega(v)


def bounds(p: Row,s=2,x=ONE):
    if not x or not 2<=s<len(p) or len(p[0])!=2 or p[s-1] not in ((0,1),(1,1)):return
    if any(1<f<s or g not in (0,1,s,s+1) for f,g in p[s:]):return
    r=next((j for j,(f,g) in enumerate(p[s-1:],1) if f==1),None)
    if not r:return
    def inner(f):return f-s+1 if f>=s else 0
    t=ONE+tuple((inner(f),inner(g)) for f,g in p[s:])
    w=weight(t,r)
    u=ONE+tuple((inner(f) or 1,inner(g) if g!=1 else 1) for f,g in p[s:])
    y=raise_seed(profile(u)).apply(x)
    return Interval(s+r-1,w,y)


@lru_cache(8192)
def exact(p: Row,s=2,x=ONE):
    v=bounds(p,s,x)
    if not v or not o.level(v.lower):return
    z=o.read_standard(v.upper)
    a=index(o.read_standard(x))
    b=o.add(a,v.lower)
    assert z==o.eps(z) and o.cmp(b,index(z))<=0,(p,s,x,v)
    if b==index(z):
        return v.upper


@lru_cache(4096)
def solve(p: Row,s=2,n=ONE,x=ONE):
    if n and (y:=exact(p,s,x)):
        a=times(n,y)
        assert standard(a)
        return Answer(a,y)


@lru_cache(4096)
def auto(p):
    if len(p)<4 or len(p[0])!=2:return
    for q in (p,bypass(p)):
        if q[1][1] and any(g==2 for f,g in q[2:]):
            if v:=solve(q):return v


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=auto(p):
        print('N',fmt(v.n))
        print('X',fmt(v.x))
    elif z:=bounds(p):
        print('first mark',z.at,'lower',o.show(z.lower),'upper',fmt(z.upper))
    else:print('OUTSIDE')
