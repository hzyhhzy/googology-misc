"""Open the external and internal high edges with different weights.

A child root can acquire the first uncountable weight after its first
position, at a fixed prefix retained by each copy. See free-delayed-root.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import times
from free_bms import Row,parse,fmt,validate
from free_box import bypass
from free_colour import Position,start
from free_elevate import raise_seed
from free_fan import o,KAPPA
from free_flexible import length,evaluate
from free_forest import FIRST
from free_open_high import lift,difference
from free_pair import profile
from free_port import ONE,Answer,index,phi
from free_stable import BASE,BASE_ORD
from free_stratum import cost
from parents import standard


SECOND=o.encode(phi(FIRST,BASE_ORD))


def B(q):
    return o.log(q) if o.cmp(q,FIRST)<0 else cost(q)


@lru_cache(16384)
def value(p,d=BASE,e=SECOND):
    """p starts with the global placeholder 1 and a root at 2."""
    if len(p)==2:return ()
    items=tuple(Position(max(f-2,0),
                         None if g==3 else start(d if g==1 else e if g==2 else ONE),
                         j>3 and f==2) for j,(f,g) in enumerate(p[2:],3))
    st=evaluate(items)
    y=length(st) if p[2][0]==2 else st.state.n
    return lift(lift(o.read_standard(y),o.read_standard(e)),o.read_standard(d))


def reduce(p,s):
    if not 2<=s<len(p) or len(p[0])!=2 or max(p[s-1])>1:return
    if any(1<f<s or g not in (0,1,s,s+1) for f,g in p[s:]):return
    return ONE+(p[s-1],)+tuple((f-s+2 if f>=s else f,g-s+2 if g>=s else g)
                               for f,g in p[s:])


def base(p):
    """Index through which a new child can be assigned at least kappa."""
    if p[1][1]:return 2
    q=p[:2]
    for f,g in p[2:-1]:
        q+=((f,0 if g==2 else g),)
        if o.level(value(q)):return len(q)


def upper(p,x):
    u=ONE+tuple((max(1,f-1),max(1,g-1) if g else 0) for f,g in p[2:])
    return raise_seed(profile(u)).apply(x)


class Estimate(NamedTuple):
    anchor: int
    first: int
    delta: tuple
    y: Row
    increment: tuple


@lru_cache(8192)
def bounds(p,s=2,x=ONE):
    q=reduce(p,s)
    if not q or not x:return
    r=next((j for j,(f,g) in enumerate(q,1) if f==1),None)
    if not r or r==len(q) or not (h:=base(q)):return
    delta=difference(value(q[:max(h,r)]),value(q))
    y=upper(q,x)
    u=difference(index(o.read_standard(x)),index(o.read_standard(y)))
    return Estimate(h+s-2,r+s-2,delta,y,u)


@lru_cache(8192)
def solve(p,s=2,n=ONE,x=ONE):
    if not n or not (a:=bounds(p,s,x)):return
    if len(a.increment)==1 and o.cmp(a.delta,B(a.increment))>=0:
        assert standard(a.y)
        return Answer(times(n,a.y),a.y)


@lru_cache(4096)
def auto(p):
    if len(p)<4 or len(p[0])!=2:return
    for q in (p,bypass(p)):
        if any(g==2 for f,g in q[2:]) and any(g==1 for f,g in q[2:]):
            if v:=solve(q):return v


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if a:=bounds(p):
        print('prefix',a.anchor,'first return',a.first)
        print('lower',o.show(a.delta),'upper',fmt(a.y))
    if v:=solve(p) or auto(p):
        print('N',fmt(v.n))
        print('X',fmt(v.x))
    else:print('OUTSIDE')
