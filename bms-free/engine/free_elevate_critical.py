"""Raise the base of a critical layer, retaining conditional completions.

See free-elevate-critical.zh-CN.md. The correction uses the whole sequence
of mark and event increments, not only the last cumulative counts.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import times
from free_activity import last
from free_bms import Row,fmt,parse,validate
from free_critical import profile
from free_elevate import inner,raise_seed
from free_elevate_late import bounded
from free_fan import o
from free_forest import FIRST
from free_late import boundary
from free_port import ONE,Answer,phi
from free_stable import BASE,fill


@lru_cache(8192)
def key(t: Row):
    edge=boundary(t)
    if edge and edge[1]==BASE:
        w=raise_seed(profile(t)).formal
        assert o.cmp(w,FIRST)>=0 or not o.support(w,1)
        return w


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (t:=inner(p,b)) and p[b-1][0] and (w:=key(t)):
        return o.encode(phi(w,o.read_standard(x)))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not x or not n or not (t:=inner(p,b)) or not p[b-1][0]:
        return
    if w:=key(t):
        y=phi(w,o.read_standard(x))
        if last(t)==len(t) and bounded(t,w,y) or key(fill(t,2))==w:
            z=o.encode(y)
            return Answer(times(n,z),z)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if x:=red(p):
        print('X',fmt(x))
        a=solve(p)
        print('N',fmt(a.n) if a else 'UNKNOWN')
    else:
        print('OUTSIDE')
