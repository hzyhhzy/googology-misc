"""Nested high edges at layer heads with a bound on unreceived packets.

A grounded value is evaluated at d=epsilon_0, then lifted one level.
See free-open-balanced.zh-CN.md for the substitution and closure lemmas.
"""
from __future__ import annotations

from arithmetic import log_head, units, concat, next_epsilon
from free_bms import Row,parse,fmt,validate
from free_fan import o,KAPPA
from free_forest import Sweep,Tree
from free_open import E,finish
from free_open_high import lift
from free_open_nested import (
    Packet, Slot, GREY, copies, join, solid, packet, tree, group, spans, syntax, play,
)


def boundary(c: tuple[Slot,...]):
    """One local grounded fan. Reject a hidden packet larger than the head count."""
    actual,opened=Sweep(1),Sweep(1)
    x=o.read_standard(c[0].data.state.x)
    last=1
    active=c[0].data
    for i,(f,z) in enumerate(c[1:],2):
        w=o.read_standard(z.state.x) if z else o.ONE
        raw=actual.enter(i,f,w,True)
        delta=opened.enter(i,f,w if z else KAPPA,True)
        if not raw and o.cmp(o.eps(w),o.eps(x))>0:
            return
        if o.level(delta):
            start=x if z else o.maximum(x,o.eps(raw))
            x=o.collapse(start,delta,1,raw,verify=True)
            last=i
            y=o.encode(x)
            active=solid(y)
            if z:
                assert w!=x or z.state.gamma==y
                n=z.state.n
                tail=n if log_head(n)!=z.state.gamma else concat(*list(units(n))[1:])
                active=packet(join(active.word,copies(GREY,tail)),y)
        else:
            assert raw==delta
            x=o.mul(x,raw)
        assert o.cmp(o.eps(w),o.eps(x))<=0
    return last,active,o.encode(x)


def calculate(p: Row,t: Tree,d=E) -> Packet | None:
    c=group(p,t,d,calculate)
    if not c or not (step:=boundary(c)):
        return
    j,e,x=step
    assert all(f<=1 or f>j for f,z in c[j:])
    local=(Slot(0,e),)+tuple(Slot(f if f<=1 else f-j+1,z) for f,z in c[j:])
    intervals=spans(local)
    assert intervals is not None
    u,blocks=syntax(local,intervals)
    w=play(u,blocks,e)
    assert w.state.x==x
    assert w.state.n<next_epsilon(x)
    if log_head(x)==x:
        assert w.state.gamma==x
    return w


def solve(p: Row,b=2,x=None):
    t=tree(p,b)
    if t and (x or b==2) and (z:=calculate(p,t)):
        return finish(lift(o.read_standard(z.state.n)),o.read_standard(x) if x else o.ONE)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    ans=solve(p)
    print(fmt(ans) if ans else 'OUTSIDE')
