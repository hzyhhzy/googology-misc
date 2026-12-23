"""Fill a blank low cell in any context, using a later fan activation."""
from __future__ import annotations
from typing import NamedTuple
from free_bms import Row
from free_lift import reach,NEXT,E0
from free_fan import o
from arithmetic import times


class Gate(NamedTuple):
    start: int
    stop: int

    def apply(self,p: Row):
        i=self.start-1
        assert p[i][0]==0
        return p[:i]+((1,p[i][1]),)+p[i+1:]


def gate(p,b,t):
    """The high control at t cuts at b. The intervening columns are a fan."""
    if not 1<b<t<=len(p) or p[t-1][1]!=b or p[t-1][0]<b:
        return False
    if any(g>1 or 1<f<b for f,g in p[b-1:t-1]):
        return False
    if not any(f==1 for f,g in p[b-1:t-1]):
        return False
    q=((0,0),)+tuple((f-b+2 if f>=b else f,g) for f,g in p[b-1:t-1])
    q+=((p[t-1][0]-b+2,2),)
    v=reach(q)
    return v is not None and v.fixed==NEXT and v.delta==NEXT


def choices(p):
    if not p or len(p[0])!=2:
        return
    for j,(a,b) in enumerate(p,1):
        if b>1 and not p[b-1][0] and gate(p,b,j):
            yield Gate(b,j)


def fill(p):
    while (g:=next(choices(p),None)):
        p=g.apply(p)
    return p


def finish(p,n,x):
    """Solve the activated sector using the data n,x of its arbitrary prefix."""
    if x is None and n<E0:
        x=((0,0),)
    if x is None:
        return
    v=o.read_standard(x)
    y=o.encode(o.collapse(v,NEXT,1,o.ONE,verify=True))
    return times(n,y),y
