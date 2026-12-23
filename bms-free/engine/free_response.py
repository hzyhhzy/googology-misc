"""The raw and uncorrected marked opening of any two-row layer tree.

In response(), the last outer high is replaced by a detached low segment
with a prescribed principal weight. See free-response.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from free_bms import Row,parse,fmt,validate
from free_flexible import evaluate,length
from free_fan import o
from free_forest import truncate
from free_loose import group
from free_open_nested import tree,ONE
from free_open_high import lift,difference
from free_stable import Count,BASE,BASE_ORD


def packet(p,t,d,trial=None):
    def child(q,u,base):
        return packet(q,u,base,trial)
    c=group(p,t,d,child)
    if trial is not None and t.end==len(p):
        # The last physical column can itself be a singleton layer.
        from free_colour import start,Position
        if not t.children or t.children[-1].end<t.end:
            f,z,m=c[-1]
            assert z
            c=c[:-1]+(Position(f,start(trial),m),)
    return evaluate(c)


def measure(p,t,d,trial=None):
    v=packet(p,t,d,trial)
    a=length(v) if p[t.first-1][0] else v.state.n
    return o.read_standard(a)


@lru_cache(16384)
def counts(p,t):
    high=measure(p,t,BASE)
    raw=measure(p,t,ONE)
    return Count(raw,lift(high,BASE_ORD))


def mark(p: Row,b=2):
    if not p or len(p[0])!=2:
        return
    if t:=tree(p,b,coloured=True,plain=True):
        return counts(p,t)


def response(p: Row,z=None,b=2,d=BASE):
    """Formal relative increment. Use a base d above z with end index >= J."""
    if p[-1][1]!=1 or not (t:=tree(p,b,coloured=True,plain=True)):
        return
    base=o.read_standard(d)
    assert z is None or z<d
    v=measure(p,t,d,z)
    old=measure(p[:-1],truncate(t),d) if len(p)>b else ()
    return lift(difference(old,v),base)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if c:=mark(p):
        print('raw',o.show(c.raw))
        print('formal',o.show(c.formal))
        if p[-1][1]==1:
            print('last',o.show(response(p)))
    else:
        print('OUTSIDE')
