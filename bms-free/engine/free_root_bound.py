"""Two different external high weights, with arbitrary low addresses between
the two local high targets.  A lower estimate only; a separate certificate
for the upper endpoint is always required.  See free-root-bound.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import log_head,plus
from free_bms import Row,parse,fmt,validate
from free_colour import Position,start
from free_delayed_root import B,BASE,SECOND,value
from free_bounds import closure
from free_box import bypass
from free_fan import o
from free_fill import reduce
from free_flexible import evaluate,length
from free_limits import Limit
from free_low_prefix import Low
from free_open_high import difference,lift
from free_peel import solve as peel
from free_port import ONE,Answer,index
from free_separate import diff
from free_visible import solve as visible
from parents import standard


class Lower(NamedTuple):
    anchor: int
    first: int
    delta: tuple


def layer_count(fan,b,k):
    """The disjoint union of exits to k from the right-hand fan."""
    w=evaluate(tuple(Position(max(0,f-b+1),start(x) if x else None,i>0 and f==k)
                     for i,(f,x) in enumerate(fan)))
    return length(w) if fan[0][0]==k else w.state.n


@lru_cache(16384)
def count(p,b,d=BASE,e=SECOND):
    """Global column 1, root 2, ordinary low addresses [3,b), fan [b,n]."""
    if b==3:return value(p,d,e)
    u=Low()
    ans=()
    fan=[]
    old={}
    for i,(f,g) in enumerate(p[2:],3):
        assert g in (0,1,2,b)
        x=ONE if not g else d if g==1 else e if g==2 else None
        if i<b:
            frame=u.feed({f:Limit(log_head(x))} if f>=2 else {},i)
        else:
            fan.append((f,x))
            a={}
            for k in {j for j,v in fan if 2<=j<b}:
                m=layer_count(fan,b,k)
                r=diff(old.get(k,()),m)
                old[k]=m
                if r:a[k]=Limit(log_head(r))
            frame=u.feed(a)
        if 2 in frame:ans=plus(ans,frame[2].exp().value)
    return lift(lift(o.read_standard(ans),o.read_standard(e)),o.read_standard(d))


def narrow(p,b):
    """Shorten every other high edge to its first allowed ancestor."""
    redirect=[0]
    q=[]
    for i,(f,g) in enumerate(p,1):
        q.append((f,redirect[g]))
        redirect.append(i if i in (1,2,b) else redirect[g])
    return tuple(q)


@lru_cache(16384)
def lower(p,b):
    assert b>=3
    r=next((i for i,(f,g) in enumerate(p,1) if f==1),0)
    if not r or r==len(p):return
    p=narrow(p,b)
    if p[1][1]:
        h=2
    else:
        q=p[:2]
        for f,g in p[2:-1]:
            q+=((f,0 if g==2 else g),)
            if o.level(count(q,b)):
                h=len(q)
                break
        else:return
    return Lower(h,r,difference(count(p[:max(r,h)],b),count(p,b)))


def complete(p):
    """Raise low zeroes and returns to 1 to the root. Keep later high edges."""
    return ONE+((1,1),)+tuple((max(2,f),g) for f,g in p[2:])


@lru_cache(8192)
def upper(p):
    """The exact rank of the completion, or a further marked extension."""
    if (v:=peel(p)):return v
    q=reduce(p)
    if q!=p and (v:=peel(q)):return v
    return min(visible(closure(p)),visible(closure(q)))


def meet(y,delta):
    a=o.read_standard(y)
    if a!=o.eps(a):return False
    k=index(a)
    d=o.cmp(delta,B(k))
    assert d<=0,(fmt(y),o.show(delta),o.show(k))
    return not d and len(k)==1


@lru_cache(8192)
def solve(p):
    if len(p)<4 or len(p[0])!=2:return
    hi={g for f,g in p if g>2}
    if not hi or not any(g==2 for f,g in p):return
    if not any(f==2 for f,g in p):return
    for b in sorted(hi):
        v=lower(p,b)
        if not v or not o.level(v.delta):continue
        y=upper(complete(p))
        if meet(y,v.delta):
            assert standard(y)
            return Answer(y,y)


@lru_cache(4096)
def auto(p):
    if len(p)<4 or len(p[0])!=2:return
    q=bypass(p)
    return solve(q) or (solve(p) if q!=p else None)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=auto(p):
        print('N',fmt(v.n))
        print('X',fmt(v.x))
    else:print('OUTSIDE')
