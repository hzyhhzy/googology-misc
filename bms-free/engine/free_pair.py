"""Two-row first-colour projection with all later high targets in {0,1,b}."""
from __future__ import annotations
from functools import lru_cache
from free_bms import Row,parse,fmt,validate
from free_late import flat,boundary
from free_stable import BASE,ONE,play,total,fill,o
import free_stable
import free_late
import free_critical


@lru_cache(8192)
def profile(p: Row,b=2):
    if not flat(p,b):
        return
    edge=boundary(p,b)
    branch=free_stable if not edge else free_critical if edge[1]==BASE else free_late
    steps=branch.profile(p,b)
    assert steps
    return steps


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (s:=profile(p,b)):
        return o.encode(play(s,o.read_standard(x)))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not x or not n or not (y:=red(p,b,x)):
        return
    if y==red(fill(p,b),b,x):
        return total(n,x,y)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if y:=red(p):
        print('X',fmt(y))
        n=solve(p)
        print('N',fmt(n) if n else 'UNKNOWN')
    else:
        print('OUTSIDE')
