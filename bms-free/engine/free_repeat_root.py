"""Repeat a root with no internal low return to its head, arbitrarily often.

The upper level is controlled by a single open limit on the local fan.
Both occurrences and attained endpoints matter. See free-repeat-root.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from arithmetic import head,log_head,plus,times_power
from free_bms import Row,parse,fmt,validate
from free_elevate import inner
from free_fan import o,KAPPA
from free_fan_length import ONE,omega,rounded
from free_flows import measure
from free_limits import ZERO,ONE_L,Limit,mx
from free_port import Answer,phi
from parents import standard


class Totals(NamedTuple):
    tags: Limit
    gaps: Limit
    size: Limit


@lru_cache(8192)
def limits(t: Row,y: Row,exact=False):
    """D count, leading exponent of G count, leading exponent of total."""
    q=g=m=ZERO
    for i in range(2,len(t)+1):
        v=measure(t[:i],2,y,exact)
        if v.tags is not None:
            q=q.add(v.tags.exp().close())
        if t[i-1][1]==1:
            q=q.add(ONE_L)
        g=mx(g,v.gaps)
        m=mx(m,v.size)
    return Totals(q,g.close(),m.close())


def strict(z: Limit):
    """Least additive principal strictly exceeding all members of the family."""
    if not z.value:return ONE
    a=head(z.value)
    if a==z.value and not z.outer:return a
    return times_power(a,ONE)


def root_limit(t: Row,n: Row,x: Row):
    y=o.encode(phi(o.mul(KAPPA,o.ONE),o.read_standard(x)))
    q,g,m=limits(t,y)
    k=max(y,strict(q.exp()),strict(g))
    u=m.add(ONE_L).value
    z=omega(max(plus(log_head(n),k),rounded(u,k)))
    assert standard(z) and z>=y
    return Answer(z,y)


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not x or not n or len(p)<=b or p[-1]!=(b,0) or p[b-1]!=(1,1):
        return
    t=inner(p[:-1],b)
    if t and not any(f==1 or g>2 for f,g in t):
        return root_limit(t,n,x)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if v:=solve(p):
        print('N',fmt(v.n))
        print('X',fmt(v.x))
    else:
        print('OUTSIDE')
