"""Open all returns to column one when every local high pulse stays fixed.

Covers nested layers, including several low exits and arbitrary empty slots.
See free-stable.zh-CN.md. The raw count matters when the initial head is small.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import log_head,times_power
from free_bms import Row,fmt,parse,validate
from free_fan import o
from free_flexible import evaluate,length
from free_forest import truncate
from free_loose import group,fill
from free_open_high import lift,difference
from free_open_nested import tree,ONE
from free_weighted import scan
from parents import diagonal,standard

BASE=diagonal(2,3)
BASE_ORD=o.read_standard(BASE)


class Count(NamedTuple):
    raw: tuple
    formal: tuple


def packet(p,t,d):
    """A large concrete base exposes all pulses which depend on that base."""
    c=group(p,t,d,packet)
    if not c:
        return
    if d==BASE and any(z.value>=d for z in scan(c)[0][1:]):
        return
    return evaluate(c)


def measure(p,t,d):
    v=packet(p,t,d)
    if v is not None:
        z=length(v) if p[t.first-1][0] else v.state.n
        return o.read_standard(z)


@lru_cache(16384)
def counts(p,t):
    high=measure(p,t,BASE)
    if high is None:
        return
    raw=measure(p,t,ONE)
    assert raw is not None
    a=lift(high,BASE_ORD)
    assert o.cmp(o.support(a,1),o.eps(raw))<=0
    return Count(raw,a)


@lru_cache(8192)
def profile(p: Row,b=2):
    if not p or len(p[0])!=2:
        return
    if not (t:=tree(p,b,coloured=True,plain=True)):
        return
    out=[]
    while True:
        v=counts(p[:t.end],t)
        if v is None:
            return
        out.append(v)
        if t.first==t.end:
            break
        t=truncate(t)
    old=Count((),())
    steps=[]
    for v,(f,g) in zip(reversed(out),p[b-1:]):
        r=difference(old.raw,v.raw)
        a=difference(old.formal,v.formal)
        assert len(a)<=1 and len(r)<=1 and bool(a)==bool(r)
        assert o.level(a) or a==r
        steps.append((r,a,g==1))
        old=v
    return tuple(steps)


def play(steps,x):
    for r,a,strict in steps:
        if not a:
            continue
        if not o.level(a):
            x=o.mul(x,a)
            continue
        base=o.maximum(x,o.eps(r)) if strict else x
        x=o.collapse(base,a,1,r,verify=True)
    return x


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (steps:=profile(p,b)):
        return o.encode(play(steps,o.read_standard(x)))


def equal(p: Row,b=2):
    """Pointwise equality for all prefixes, allowing a fill at the first slot."""
    if steps:=profile(p,b):
        if steps==profile(fill(p,b),b):
            return steps


def total(n,x,y):
    """Whole prefix copies: x theta = y implies N = n theta."""
    if x==y:
        return n
    a=difference(o.read_standard(log_head(x)),o.read_standard(log_head(y)))
    return times_power(n,o.encode(a))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or not x or not (y:=red(p,b,x)):
        return
    if y!=red(fill(p,b),b,x):
        return
    a=total(n,x,y)
    assert standard(a) and a>=y
    return a


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if a:=red(p):
        for i,(r,v,s) in enumerate(profile(p),2):
            print(i,o.show(r),o.show(v),'strict' if s else '')
        print('X',fmt(a))
        n=solve(p)
        print('N',fmt(n) if n else 'UNKNOWN')
    else:
        print('OUTSIDE')
