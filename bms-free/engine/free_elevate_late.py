"""Lift a flat program after its final large interior high activation.

In the length estimate the two different openings have independent bounds.
See free-elevate-late.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import times
from free_activity import last
from free_bms import Row,fmt,parse,validate
from free_elevate import inner
from free_fan import Sweep,KAPPA,o
from free_forest import FIRST
from free_late import boundary
from free_pair import profile
from free_port import ONE,Answer,phi
from free_stable import BASE,fill
from free_stratum import lower


@lru_cache(8192)
def key(t: Row):
    edge=boundary(t)
    if edge and edge[1]>BASE:
        w=lower(t)
        assert w and (o.cmp(w,FIRST)>=0 or not o.support(w,1))
        return w


def bounded(t,w,y):
    """Given the first-colour answer y, is every concrete opening below y?"""
    for r,v,_ in profile(t):
        if o.cmp(r,y)>=0 or o.cmp(v,w)>=0:
            return False
    if o.cmp(w,FIRST)>=0:
        return True
    # For the second opening a < y, replace the weights a by y.
    sw=Sweep()
    for i,(f,g) in enumerate(t[2:],2):
        v=sw.enter(i,max(f-1,0),KAPPA if g==2 else y if g else o.ONE)
        if o.cmp(v,w)>=0:
            return False
    return True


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
        if last(t)==len(t) and bounded(t,w,y) or lower(fill(t,2))==w:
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
