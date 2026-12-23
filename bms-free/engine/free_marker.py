"""A trailing mark in the first packet, via two ordinary length computations.

Replace that mark by an independent large packet, then divide on the left.
Used to attach (0,1) followed by any sequence of flat inner layers.
See free-marker.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import (head,log_head,next_epsilon,ordinal_sum,plus,times,
                        times_power,units)
from free_band import extend,flat
from free_bms import Row,parse,fmt,validate
from free_elevate import inner
from free_fan_length import ONE,State,omega
from free_flat import Packet,low_tail
from free_activity import last
from free_port import glue
from free_separate import diff,read
from parents import standard


@lru_cache(8192)
def cuts(t: Row):
    if t==ONE:return ()
    if t and len(t[0])==2:
        for b in range(2,len(t)+1):
            if flat(t,b) and (earlier:=cuts(t[:b-1])) is not None:
                return earlier+(b,)


def prefixes(t: Row,a: State):
    path=cuts(t)
    if path is None:
        return
    # The b=2 interface fixes X=1. Reserve a second, unreferenced column
    # so the caller-supplied packet state is used at the first layer too.
    u=glue(ONE+ONE,t)
    yield a
    for b,j in zip(path,path[1:]+(len(t)+1,)):
        for i in range(b,j):
            z=extend(u[:i+1],b+1,a)
            yield z
        a=z


def divide(big: Row,e: Row):
    """Ordinal quotient on the left by a principal e."""
    u=log_head(e)
    return ordinal_sum(omega(diff(u,log_head(h))) for h in units(big) if h>=e)


@lru_cache(8192)
def counts(t: Row,x: Row):
    """For each prefix, the number of copies of C in (x C) <T>."""
    if cuts(t) is None or not x:return
    base=State(plus(x,ONE),x,log_head(x))
    e=next_epsilon(tuple(prefixes(t,base))[-1].n)
    out=[]
    for z in prefixes(t,State(e,x,log_head(x))):
        h=divide(z.n,e)
        assert h and h<e and times(e,h)<=z.n<times(e,plus(h,ONE)),(t,x,e,z,h)
        out.append(h)
    return tuple(out)


@lru_cache(8192)
def off(t: Row,a: State):
    """State after A H T, given the state of A and t=O T."""
    if not a or not (c:=counts(t,a.x)):
        return
    outer=State(plus(a.n,ONE),a.x,a.gamma)
    # First read the dummy, the copy of A, and its own low return.
    n=times_power(plus(ONE,a.n),ONE)
    old=outer.n
    for i,z in enumerate(prefixes(t,outer)):
        if not i:continue
        q=diff(c[i-1],c[i])
        v=diff(old,z.n)
        if q:
            assert head(q)==q and q>ONE and head(v)==v,(t,a,i,q,v)
        n=read(n,q,v)
        old=z.n
    n=plus(a.n,n)
    assert standard(n)
    return State(n,a.x,a.gamma)


@lru_cache(4096)
def marked_copy(t: Row,u: State):
    """An active prefix with a trailing tag on its initial packet."""
    m,y,gamma=u
    assert log_head(m)==gamma and head(m)==m
    if t==ONE:
        return Packet(log_head(y),gamma,None,True)
    if not (c:=counts(t,y)):return
    a=tuple(prefixes(t,State(plus(m,ONE),y,gamma)))[-1]
    assert last(t)==len(t) and a.n==head(a.n) and c[-1]==head(c[-1]) and c[-1]>ONE
    return Packet(log_head(a.x),log_head(a.n),log_head(c[-1]),False)


def passive(p: Row,read):
    """Returns to 1 and one other high target, after all low activity."""
    if not p or len(p[0])!=2:return
    r=last(p)
    if r==len(p):return
    targets={g for f,g in p[r:] if g>1}
    if len(targets)!=1:return
    s=next(iter(targets))
    if s>r or p[s-1]!=(1,1) or any(0<f<=r for f,g in p[r:]):
        return
    t=inner(p[:r],s)
    if not t or cuts(t) is None:return
    if not (a:=read(p[:r])):return
    v=marked_copy(t,a)
    w=tuple((f-r if f else 0,2 if g==s else g) for f,g in p[r:])
    n=plus(a.n,low_tail(w,a.x,v,a.n))
    assert standard(n)
    return State(n,a.x,a.gamma)


def solve(p: Row,b=2,a=None):
    if b==2:a=State(ONE,ONE,())
    if not a or not (t:=inner(p,b)) or cuts(t) is None:
        return
    if not p[b-1][0]:
        return off(t,a)
    if not any(f==1 for f,g in t) and any(g==1 for f,g in t):
        y=next_epsilon(a.x)
        n=times(a.n,y)
        return off(t,State(n,y,log_head(n)))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if h:=solve(p):
        print(fmt(h.n))
    else:
        print('OUTSIDE')
