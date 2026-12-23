"""Three possible positive high targets 1, 2, b with low returns via 2.
See free-twin.zh-CN.md. All positions are numbered in the original input.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import times
from free_bms import Row,parse,fmt,validate
from free_box import bypass
from free_colour import Position,start
from free_delayed_root import BASE,SECOND
from free_fan import Sweep,o,KAPPA
from free_forest import FIRST,LAMBDA
from free_open_high import difference
from free_port import ONE,Answer,phi
from free_root_bound import count,complete,lower,meet
from free_weighted import scan
from parents import standard


class Step(NamedTuple):
    end: int
    raw: tuple
    formal: tuple
    strict: bool
    marks: tuple
    ticks: tuple


def domain(p,b):
    return (3<=b<=len(p) and len(p[0])==2 and p[1]==(1,1)
            and all(f>=2 and g in (0,1,2,b) for f,g in p[2:])
            and any(g==2 for f,g in p))


@lru_cache(8192)
def boundary(p,b):
    cells=tuple(Position(max(f-b+1,0),None if g==b else
                        start(BASE if g==1 else SECOND if g==2 else ONE),False)
                for f,g in p[b-1:])
    pulses,_=scan(cells)
    if len(pulses)>1:
        i,_,y=pulses[-1]
        if y>=SECOND:return b+i-1,y==SECOND
    return b,False


def price(p,b,j):
    """Identify the regulars of the two inner high targets for one pulse."""
    s=Sweep()
    for i,(f,g) in enumerate(p[b:j],2):
        t=s.enter(i,max(f-b+1,0),KAPPA if g==1 else LAMBDA if g else o.ONE)
    assert o.cmp(t,LAMBDA)>0
    return t


def ticks(p,b,j):
    """All positive low paths reach 2. Every completed copy contributes a tick."""
    def dest(f):
        return 0 if f==2 else f+(f>j)
    q=p[:2]+tuple((dest(f),g) for f,g in p[2:])
    return count(q[:j]+((2,0),)+q[j:],b)


def steps(p,b):
    j,critical=boundary(p,b)
    tag=price(p,b,j) if critical else ()
    raw=p[:2]+tuple((f,0 if g==2 else g) for f,g in p[2:])
    a=c=u=()
    for i in (*range(3,b),*range(j,len(p)+1)):
        r=count(raw[:i],b)
        v=count(p[:i],b)
        h=ticks(p[:i],b,j) if tag and i>=j else ()
        cr,vr,t=difference(c,r),difference(a,v),difference(u,h)
        c,a,u=r,v,h
        inc=o.maximum(vr,o.mul(tag,o.log(t))) if t else vr
        assert len(inc)==1 and len(cr)==1 and (o.level(inc)==2 or inc==cr),(fmt(p),b,i)
        yield Step(i,cr,inc,p[i-1][1]==2 or i==j and j>b,vr,t)


@lru_cache(8192)
def weight(p,b):
    if not domain(p,b):return
    w=KAPPA
    for _,c,a,strict,_,_ in steps(p,b):
        if o.level(a)<2:w=o.mul(w,c)
        else:w=o.collapse(o.maximum(w,o.eps(c)) if strict else w,a,2,c,verify=True)
    assert o.cmp(w,FIRST)>=0
    return w


def solve(p,b,n=ONE,x=ONE):
    if not n or not x or not (w:=weight(p,b)):return
    y=o.encode(phi(w,o.read_standard(x)))
    assert standard(y)
    return Answer(times(n,y),y)


def bound(p,b):
    q=complete(p)
    if not domain(q,b):return
    if p==q:return solve(q,b)
    m=lower(p,b)
    if not m or not o.level(m.delta):return
    v=solve(q,b)
    if meet(v.n,m.delta):return v


@lru_cache(4096)
def auto(p):
    if len(p)<4 or len(p[0])!=2:return
    for q in (p,bypass(p)):
        hi={g for f,g in q if g>2}
        if len(hi)==1 and any(g==2 for f,g in q):
            if v:=bound(q,next(iter(hi))):return v


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=auto(p):
        print('N',fmt(v.n))
        print('X',fmt(v.x))
    else:print('OUTSIDE')
