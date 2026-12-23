"""Use the count of whole-prefix copies to certify a total length."""
from __future__ import annotations
from arithmetic import times,log_head
from free_bms import Row
import free_colour
import free_outer_lift
import free_loose
import free_primed
import free_fixed
from free_open_high import lift
from free_open import E,finish
from free_fan import o
from free_surround import Gate


def full(p: Row,b=2):
    """The completion uses address 1 in each empty low slot of the suffix."""
    return p[:b-1]+tuple((f or 1,g) for f,g in p[b-1:])


def equal(p: Row,b=2):
    """Equality of formal projected numbers for all choices of the earlier prefix."""
    z=free_colour.projection(p,b)
    if z is None:
        return
    q=full(p,b)
    if q==p or z==free_colour.projection(q,b):
        return z


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=p[:1]
    if not n:
        return
    if not x and n<E:
        x=n[:1]
    if not x:
        return
    v=equal(p,b)
    if not v:
        return
    assert v>=E
    y=finish(lift(o.read_standard(v)),o.read_standard(x))
    assert y>x
    return times(n,y)


def choices(p: Row):
    if not p or len(p[0])!=2:
        return
    for b,(f,g) in enumerate(p,1):
        if b==1 or f or g>1:
            continue
        for j in range(b+1,len(p)+1):
            if 1<p[j-1][0]<b or 1<p[j-1][1]<b:
                break
            if p[j-1][1]!=b and p[j-1][0]<b:
                continue
            if (free_loose.same(p[:j],b) or equal(p[:j],b) or free_primed.equal(p[:j],b)
                    or free_outer_lift.red(p[:j],b,p[:1])
                    or (b in free_fixed.cuts(p[:j]) and b in free_fixed.cuts(full(p[:j],b)))):
                yield Gate(b,j)
                break


def fill(p: Row):
    while g:=next(choices(p),None):
        p=g.apply(p)
    return p
