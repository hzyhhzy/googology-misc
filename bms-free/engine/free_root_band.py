"""A root (1,1) or (0,1) followed by any flat two-row table.

The only links into the earlier prefix are at the root. Both high targets
inside the new table can still be used after its last active step.
See free-root-band.zh-CN.md and free-root-flows.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import head,log_head,next_epsilon,plus,times
from free_activity import last
from free_band import packet
from free_bms import Row,parse,fmt,validate
from free_colour import Position
from free_elevate import inner,raise_seed
from free_fan import o
from free_fan_length import ONE,State,omega,rounded,solve as fan
from free_flat import Packet,Stack
from free_flexible import core,evaluate
from free_forest import FIRST
from free_marker import marked_copy,off
from free_pair import profile
from free_root_flows import compute
from free_unary import normalize as unary_nf
from parents import standard


def flat(t: Row):
    return t and len(t[0])==2 and all(g<=2 for f,g in t)


@lru_cache(8192)
def action(t: Row):
    return raise_seed(profile(t) if len(t)>1 else ())


def red(p: Row,b=2,x=None):
    if b==2:x=ONE
    if x and flat(t:=inner(p,b)):
        return action(t).apply(x) if p[b-1][0] else x


def extent(w,g):
    """Last location reached from a high cut of the selected kind."""
    k=0
    for i,(f,a) in enumerate(w,1):
        if a==g or 0<f<=k:k=i
    return k


def secondary(t: Row,u: Packet):
    """A high cut at the second address. Track both private marks."""
    # v measures length and the mark at the end of the first kind of packet.
    assert not u.trail and u.log_tags
    v=packet(t[1:],2,omega(u.log_head),omega(u.log_size))
    # Independent projection of the mark carried *inside* the first packet.
    simple=core(ONE)
    body=core(omega(u.log_head),u.log_tags)
    letters=(simple,body,None)
    c=tuple(Position(f-1 if f else 0,letters[g],False) for f,g in t[1:])
    n,x,gamma=evaluate(c).state
    assert x==omega(v.log_head)
    assert (n==omega(gamma) if gamma is not None else not n)
    assert bool(n)==any(g==1 for f,g in t[1:])
    return v,v._replace(log_tags=gamma)


def reconnect(m,z):
    """Log length after turning a cofinal mark into a private low control."""
    if z is None:return m
    assert z
    a=omega(z)
    return max(a,rounded(m,a))


def tail(t: Row,w: Row,a: State):
    """t is active, and w is the passive suffix with local low addresses."""
    if not any(g for f,g in w):return unary_nf(w)
    assert len(t)>1
    u=marked_copy(t,a)
    assert u and u.log_tags and not u.trail
    one=Packet((),(),None,False)
    k=extent(w,2)
    m,c=(),None
    if k:
        assert t[1][0] and not any(f==1 for f,g in t[2:])
        v,v1=secondary(t,u)
        first=(one,u,v1)
        second=(one,u._replace(log_tags=None),v)
        # Treat private controls 1 and 2 as inert marks until 3 is settled.
        r,s=Stack(),Stack()
        for i,(f,g) in enumerate(w[:k],1):
            r.put(i,f,first[g])
            s.put(i,f,second[g])
            if (g==1 and i<k) or (g==2 and v.trail):
                r.stack.append((i,(),None))
                s.tag(i)
            if g==2:
                r.home()
                s.home()
        assert len(r.stack)==len(s.stack)==1
        _,m,c=r.stack[0]
        _,n,z=s.stack[0]
        assert m==n and (z is None or c)
        m=reconnect(m,z)
        if c:c=reconnect(c,z)
        if w[k-1][1]==1:
            # Its last private control is outside the cofinal part.
            assert c
            m,c=plus(m,ONE),plus(c,ONE)
    j=max(k,extent(w,1))
    assert j
    if j>k:
        r=Stack(m)
        r.stack[0]=(0,m,c)
        for i,(f,g) in enumerate(w[k:j],k+1):
            assert (not f or f>k) and g<=1
            r.put(i,f,u if g else one)
            if g:r.home()
        assert len(r.stack)==1
        _,m,c=r.stack[0]
        assert c
    n=omega(reconnect(m,c))
    if j<len(w):
        n=plus(n,unary_nf(tuple((f-j if f else 0,0) for f,g in w[j:])))
    return n


@lru_cache(16384)
def extend(t: Row,a: State):
    """State of A G T, with G=(1,1) and t=O T."""
    r=last(t)
    if r==1:
        y=next_epsilon(a.x)
        n=times(a.n,y)
        b=State(n,y,log_head(n))
        if len(t)==1:return b
        if any(g==1 for f,g in t):
            return off(t,b)
        q=tuple((f-1 if f else 0,g//2) for f,g in t[1:])
        return State(plus(n,fan(q).n),y,b.gamma)
    if r<len(t):
        b=extend(t[:r],a)
        w=tuple((f-r if f else 0,g) for f,g in t[r:])
        assert all(f>=0 for f,g in w)
        return State(plus(b.n,tail(t[:r],w,b)),b.x,b.gamma)
    v=action(t)
    y=v.apply(a.x)
    if t[1][0] or o.cmp(v.formal,FIRST)>=0:
        n=times(a.n,y)
    else:
        z=compute(t,a.x)
        assert z and z.check and z.x==y,(t,a,z,y)
        previous=extend(t[:-1],a)
        n=omega(max(plus(log_head(previous.n),z.h),rounded(z.reg.size.value,z.h)))
    assert head(n)==n and n>=y
    return State(n,y,log_head(n))


def solve(p: Row,b=2,a=None):
    if b==2:a=State(ONE,ONE,())
    if not a or not flat(t:=inner(p,b)):return
    v=extend(t,a) if p[b-1][0] else off(t,a)
    assert standard(v.n) and v.n>=v.x and v.n>a.n and v.x>=a.x,(p,b,a,v)
    return v


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if z:=solve(p):
        print('N',fmt(z.n))
        print('X',fmt(z.x))
        print('gamma',fmt(z.gamma))
    else:
        print('OUTSIDE')
