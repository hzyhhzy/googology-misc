"""A finite transient before a cofinal increment in arbitrary height.

If no link survives and there is no external edge, the later increments
are identical. See free-eventual.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import plus,times_power
from free_bms import Row,control,expand,parse,fmt,validate
from free_frontier import Cell,diff,earliest,paths,trace
from parents import standard


class Seam(NamedTuple):
    transitions: tuple[int,...]
    orbit: tuple[int,...]       # from 1 through the first stationary value
    external: bool

    @property
    def delay(self):
        return max(0,len(self.orbit)-2)

    @property
    def constant(self):
        return not self.external and self.orbit[-1]==len(self.transitions)


def demand(p: Row,m: int,u: int):
    """First exposed row at the previous head for every seam source."""
    block=tuple(tuple(a+1-u if a>=u else 0 for a in c) for c in p[u-1:-1])
    # Once a cut lands to the left of the seam, the old (unmodified)
    # seam can be reached again, including its lower rows.
    block+=(tuple(a+1-u if a>=u else 0 for a in p[-1][:m-1])
            +(0,)*(len(p[0])-m+1),)
    for r,v in enumerate(p[-1][:m-1],1):
        if v<u:
            yield m
            continue
        i=v+1-u
        c=(0,)*(r-1)+(i,)+(0,)*(len(p[0])-r)
        a,t=earliest(block+(c,),len(block))
        yield min(t,m) if a==1 else m


@lru_cache(8192)
def seam(p: Row) -> Seam:
    if not p or not (m:=control(p[-1])):raise ValueError("expected a live column")
    u=p[-1][m-1]
    d=list(demand(p,m,u))+[m]
    for i in range(m-2,-1,-1):
        d[i]=min(d[i],d[i+1])
    out=[1]
    while (r:=d[out[-1]-1])!=out[-1]:
        assert r>out[-1]
        out.append(r)
    external=(any(0<v<u for v in p[-1][:m-1]+p[u-1][m-1:]) or
              any(0<v<u for c in p[u:-1] for v in c))
    return Seam(tuple(d),tuple(out),external)


class Certificate(NamedTuple):
    case: str
    delay: int
    term: int
    cut: Cell
    widths: tuple[int,...]
    shift: int


def prove(p: Row,k: int):
    """Embed [delay+1,k] again to the right of P[k], by an actual descent."""
    z=seam(p)
    s=z.delay
    if k<=s:raise ValueError("k must exceed the transient")
    m=len(z.transitions)
    u=p[-1][m-1]
    w=len(p)-u
    if z.constant:
        return Certificate('constant',s,2*k-s,(u,m),(),(k-s)*w)
    left=len(p)-1+s*w
    t=earliest(expand(p,s+1),left)
    assert t[0]<=u,(fmt(p),z,t)
    q=expand(p,k+1)
    h=left+(k-s)*w
    path=paths(q,h)[t]
    widths,shift=trace(q,path,h)
    return Certificate('external' if z.external else 'feedback',s,k+1,t,widths,shift)


def repeat(a: Row,b: Row):
    if b<=a:raise ValueError("need a strict extension")
    v=diff(a,b)
    z=plus(a,times_power(v,((0,)*len(b[0]),)))
    assert standard(z)
    return z


def solve(p: Row,read):
    if not p or not any(p[-1]):return
    s=seam(p)
    if not s.constant:return
    d=s.delay
    if (a:=read(expand(p,d))) and (b:=read(expand(p,d+1))):
        return repeat(a,b),d


if __name__=='__main__':
    import sys
    p=parse(' '.join(sys.argv[1:]))
    validate(p)
    z=seam(p)
    print(z)
    print(prove(p,z.delay+2))
