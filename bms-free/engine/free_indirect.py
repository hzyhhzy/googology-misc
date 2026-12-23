"""Three high targets with optional low zeros. See free-indirect.zh-CN.md."""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import times
from free_activity import last
from free_bms import fmt,parse,validate
from free_box import bypass
from free_fan import o,KAPPA
from free_forest import FIRST
from free_low_prefix import red as low_red
from free_open_high import difference
from free_port import ONE,Answer,phi
from free_root_bound import count
from free_single import step
from free_twin import boundary
from parents import standard


class Profile(NamedTuple):
    weight: tuple
    guarded: bool
    erased: bool


def domain(p,b):
    return (3<=b<=len(p) and len(p[0])==2 and p[1][0]==1
            and all(f!=1 and g in (0,1,2,b) for f,g in p[2:]))


def erase(p):
    return tuple((f,0 if g==2 else g) for f,g in p)


@lru_cache(8192)
def profile(p,b):
    if not domain(p,b) or boundary(p,b)[0]>b:return
    q=erase(p)
    c=v=()
    w=KAPPA if p[1][1] else o.ONE
    guarded=True
    seen=False
    for i in range(3,len(p)+1):
        strict=p[i-1][1]==2
        if strict and not seen:
            guarded=bool(o.level(w))
            seen=True
        cc=count(q[:i],b)
        vv=count(p[:i],b)
        r,a=difference(c,cc),difference(v,vv)
        c,v=cc,vv
        assert bool(r)==bool(a) and len(r)<=1 and len(a)<=1
        if a:w=step(w,r,a,2,strict)
    return Profile(w,guarded,o.level(v)<2)


def large(t):
    return (o.cmp(o.eps(t.weight),FIRST)>0 or
            t.guarded and o.cmp(t.weight,FIRST)>=0)


@lru_cache(8192)
def red(p,b,x=ONE):
    if not x or not domain(p,b):return
    t=profile(p,b)
    if t:
        if not o.level(t.weight):
            return o.encode(o.mul(o.read_standard(x),t.weight))
        if large(t):
            return o.encode(phi(t.weight,o.read_standard(x)))
    if o.level(count(p,b))<2:
        return low_red(erase(p),b,x)


def solve(p,b,n=ONE,x=ONE):
    if not n or not x or last(p)!=len(p):return
    t=profile(p,b)
    if not t or not large(t):return
    y=red(p,b,x)
    assert standard(y)
    return Answer(times(n,y),y)


@lru_cache(4096)
def auto(p,first=False):
    if len(p)<4 or len(p[0])!=2:return
    for q in (p,bypass(p)):
        hi={g for f,g in q if g>2}
        if len(hi)==1 and any(g==2 for f,g in q):
            b=next(iter(hi))
            if v:=(red(q,b) if first else solve(q,b)):return v


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    v=auto(p)
    y=auto(p,True)
    print('N',fmt(v.n) if v else 'UNKNOWN')
    print('X',fmt(y) if y else 'UNKNOWN')
