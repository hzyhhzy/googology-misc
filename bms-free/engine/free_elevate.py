"""An extra outer high edge on a stable two-row program.

The two parameters describe the first-colour action on every prefix.
The ordinary (non-strict) collapse at the outside is essential.
See free-elevate.zh-CN.md for hypotheses and proof.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import times,times_power
from free_bms import Row,fmt,parse,validate
from free_fan import KAPPA,o
from free_forest import FIRST
from free_activity import last
from free_port import ONE,Answer,scale
from free_stable import play,profile
import free_pair


class Action(NamedTuple):
    raw: tuple
    formal: tuple

    def apply(self,x=ONE):
        return o.encode(o.collapse(o.read_standard(x),self.formal,1,self.raw,verify=True))


def raise_seed(steps):
    """Evaluate the inner first-colour action at 1 and at Omega_1."""
    a=play(steps,o.ONE)
    w=KAPPA
    for r,v,_ in steps:
        if o.level(v):
            w=o.collapse(w,o.relocate(v,1,2),2,r,verify=True)
        else:
            w=o.mul(w,r)
    assert len(w)==1 and o.level(w)==1 and o.cmp(o.support(w,1),o.eps(a))<=0
    return Action(a,w)


@lru_cache(8192)
def action(t: Row):
    if t==ONE:
        return Action(o.ONE,KAPPA)
    if steps:=profile(t):
        return raise_seed(steps)


def inner(p: Row,b=2):
    if not 1<b<=len(p) or len(p[0])!=2 or p[b-1] not in ((1,1),(0,1)):
        return
    if any(0<u<b for c in p[b:] for u in c):
        return
    return ONE+tuple(tuple(u-b+1 if u else 0 for u in c) for c in p[b:])


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (t:=inner(p,b)):
        if not p[b-1][0]:
            return x
        if v:=action(t):
            return v.apply(x)


def solve(p: Row,b=2,n=None,x=None,read=None):
    if b==2:
        n=x=ONE
    if not n or not x or not (t:=inner(p,b)):
        return
    positive=all(f for f,g in t[1:])
    if not p[b-1][0]:
        if not positive:
            return
        # The disconnected case uses the port identity, also for
        # a flat program that fails the stability test.
        steps=() if t==ONE else free_pair.profile(t) or profile(t)
        if steps is not None:
            y=o.encode(play(steps,o.read_standard(x)))
            return Answer(times_power(n,scale(ONE,x,y)),x)
        return
    if v:=action(t):
        y=v.apply(x)
        if not positive and last(t)==len(t):
            # The opened terms stay below the final epsilon.
            if o.cmp(v.formal,FIRST)>=0:
                return Answer(times(n,y),y)
            if read and (local:=read(t)) and local<=y:
                return Answer(times(n,y),y)
        if not positive:
            filled=ONE+tuple((f or 1,g) for f,g in t[1:])
            high=action(filled)
            if not high or y!=high.apply(x):
                return
        return Answer(times(n,y),y)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if x:=red(p):
        print('X',fmt(x))
        from free_solver import normalize
        def read(t):
            if a:=normalize(t):
                return a.answer
        v=solve(p,read=read)
        print('N',fmt(v.n) if v else 'UNKNOWN')
    else:
        print('OUTSIDE')
