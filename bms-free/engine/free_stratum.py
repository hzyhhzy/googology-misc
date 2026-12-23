"""A lower index for a two-row root with an arbitrary nested interior.

At a sufficiently large local head the upper estimate meets this index.
See free-stratum.zh-CN.md. Arguments and results use parent addresses.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import times
from free_bms import Row,parse,fmt,validate
from free_elevate import inner
from free_fan import o,KAPPA
from free_forest import FIRST,LAMBDA
from free_open_high import difference
from free_port import ONE,Answer,index,phi
from free_response import mark
from free_major import key


def cost(q):
    """The monotone inverse used in the lower comparison, kappa <= q < Lambda."""
    assert o.level(q)==1
    a=o.eps(q)
    return o.add(a[0].body,difference(a,o.log(q)))


def decode(v):
    """Initial marks have no intermediate-level parameters after relocation."""
    i=next((i for i,t in enumerate(v) if not t.level),len(v))
    c=o.relocate(v[:i],1,2) if i else ()
    a=v[i:]
    w=o.mul((o._term(1,c),),a)
    assert cost(w)==o.add(c,a)
    return w


@lru_cache(8192)
def lower(t: Row):
    if t==ONE:
        return KAPPA
    if z:=mark(t):
        return decode(z.formal)


def lower_table(t,x=ONE):
    """Use the lower bound directly when its index is legal."""
    w=lower(t)
    if w:
        a=o.read_standard(x)
        e=o.support(w,1)
        if not e or o.cmp(index(e),o.add(index(a),w))<0:
            return o.encode(phi(w,a))


@lru_cache(8192)
def exact(t: Row):
    if v:=key(t):
        w=decode(v.local)
        assert w==o.eps(w) and o.cmp(v.local,FIRST)>=0
        assert o.level(w[0].body)==2
        return w


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (t:=inner(p,b)) and p[b-1][0] and (w:=exact(t)):
        return o.encode(phi(w,o.read_standard(x)))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if n and (y:=red(p,b,x)):
        return Answer(times(n,y),y)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    t=inner(p)
    if t and p[1][0] and (w:=lower(t)):
        print('index >=',o.show(w))
        y=lower_table(t)
        if y:
            print('X >=',fmt(y))
        a=solve(p)
        print('N',fmt(a.n) if a else 'UNKNOWN')
    else:
        print('OUTSIDE')
