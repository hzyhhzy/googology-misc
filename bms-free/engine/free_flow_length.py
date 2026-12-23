"""Relative length of the last active step of a flat two-row layer.

Works in front of a passive tail. The initial prefix may be any two-row
table if its first-colour count has already been found.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from arithmetic import log_head,head,plus,times,times_power
from free_activity import last
from free_bms import Row,validate,fmt,parse
from free_pair import flat,red,ONE
from free_separate import diff
from free_flows import Flow,measure,Limit,omega
from free_fan_length import rounded
from parents import standard


class Cost(NamedTuple):
    w: Row
    h: Row
    mu: Row
    flow: Flow
    global_bound: bool


def product_bound(g,w):
    """Sup of (a+3)w for a<g with w an infinite principal."""
    if not g:return w
    e=log_head(g)
    fixed=head(g)!=g
    return Limit(e,fixed,fixed).add(Limit(log_head(w))).exp().value


@lru_cache(16384)
def cost(p,b,x):
    y=red(p,b,x)
    old=red(p[:-1],b,x) if len(p)>b else x
    if not old or not y or old>=y:return
    w=diff(log_head(old),log_head(y))
    if w==ONE:return
    assert head(w)==w
    q=measure(p,b,y)
    assert q.marks and q.marks.exp().value<=w,(p,b,x,q,w)
    z=q.tags.exp().value if q.tags is not None else ()
    g=q.gaps.value if q.gaps is not None else ()
    if g<y:g=()
    h=max(w,z,g)
    assert head(h)==h
    return Cost(w,h,q.size.value,q,product_bound(g,w)<=h)


def active(p,b,x,n):
    """n is the entire length *before the last column*. x refers to A."""
    if not x or not n or not flat(p,b) or last(p)!=len(p):return
    f,g=p[-1]
    if f==1 and g!=b:
        return times(n,red(p,b,x)) if g else times_power(n,ONE)
    a=cost(p,b,x)
    assert a,(p,b,x,n)
    # When the global estimate fails, free-gap-bound gives the same
    # exponent by bounding intervals between successive terminal tags.
    v=omega(max(plus(log_head(n),a.h),rounded(a.mu,a.h)))
    assert standard(v)
    return v


def solve(p,b,x,read):
    if b==2:x=ONE
    if x and flat(p,b) and last(p)==len(p) and (n:=read(p[:-1])):
        return active(p,b,x,n)


if __name__=='__main__':
    from sys import argv
    from free_solver import normalize
    p=parse(' '.join(argv[1:]))
    validate(p)
    def read(q):
        if a:=normalize(q,budget=0):return a.answer
    v=solve(p,2,ONE,read)
    print(fmt(v) if v else 'OUTSIDE')
