"""A final high controller above a two-level fan."""
from __future__ import annotations

from typing import NamedTuple
from free_bms import Row,fmt,parse
from free_fan import o,KAPPA
from free_forest import Sweep,LAMBDA,FIRST
from free_open import EPS,E,finish
from free_colour import delayed
from arithmetic import times
from parents import standard

SECOND=o.collapse(LAMBDA,o.regular(3),3,o.ONE,verify=True)


class Trial(NamedTuple):
    head: tuple
    hit: tuple
    bound: tuple
    delta: tuple
    start: tuple
    stop: int


def trial(p: Row,b=2):
    if not 1<b<len(p) or len(p[0])!=2:
        return
    if p[b-1] not in ((0,1),(1,1)) and not delayed(p[:-1],b):
        return
    f,u=p[-1]
    if not f>=u>b or any(1<a<b or g not in (0,1,b) for a,g in p[b:-1]):
        return
    low,high=Sweep(b),Sweep(b)
    x=KAPPA if p[b-1][1] else o.ONE
    for i,(a,g) in enumerate(p[b:-1],b+1):
        a=0 if a==1 else a
        raw=KAPPA if g==1 else o.ONE
        weight=LAMBDA if g==b else raw
        r=low.enter(i,a,raw,True)
        w=high.enter(i,a,weight,True)
        if o.level(w)==2:
            x=o.collapse(x,w,2,r,verify=True)
        else:
            assert r==w
            x=o.mul(x,w)
        if i==u:
            high.cells[u][-1]=weight
    carry={f:o.ONE}
    for i in range(f,u,-1):
        if i in carry:
            carry={j:o.mul(v,carry[i]) for j,v in high.cells[i].items()}
    if u not in carry:
        return
    y=carry[u]
    h=high.cells[u][-1]
    z=(EPS,FIRST,SECOND)[max(o.level(h),o.level(y))]
    carry={u:z}
    for i in range(u,b,-1):
        if i in carry:
            stop=i
            carry={j:o.mul(v,carry[i]) for j,v in high.cells[i].items() if j>0}
    return Trial(h,y,z,carry.get(b,()),x,stop)


def key(p: Row,b=2):
    t=trial(p,b)
    if not t or o.level(t.delta)!=2:
        return
    assert o.cmp(t.delta,LAMBDA)>0
    return o.collapse(t.start,t.delta,2,FIRST,verify=True)


def red(p: Row,b=2,x=None):
    if not any(f==1 for f,g in p[b-1:-1]):
        return
    m=key(p,b)
    if not m:
        return
    if b==2:
        x=p[:1]
    if not x:
        return
    a=o.read_standard(x)
    # The parameter epsilon zero may occur in the new index.
    y=o.collapse(a,m,1,EPS,verify=True)
    return o.encode(y)


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=p[:1]
    if not n:
        return
    if not x and n<E:
        x=n[:1]
    if not (y:=red(p,b,x)):
        return
    z=times(n,y)
    assert standard(z)
    return z


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    z=solve(p)
    print(fmt(z) if z else 'OUTSIDE')
