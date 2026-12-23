"""Three projections of an opened first packet on a flat two-row table.

The seed d ranges cofinally below Y. The end marker is counted separately
from letters cofinal in the body. See free-root-flows.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import head,log_head,plus
from free_activity import last,changes
from free_bms import Row,parse,fmt,validate
from free_elevate import inner,raise_seed
from free_fan_length import ONE,omega,rounded
from free_fan import o
from free_forest import FIRST
from free_limits import Limit,Item,ZERO,ONE_L,mx,fee
from free_flows import measure
from free_flow_length import product_bound
from free_marker import counts
from free_pair import profile,red
from free_port import Answer
from free_separate import diff


class Registers(NamedTuple):
    tags: Limit  # log #D
    gaps: Limit  # log #G
    size: Limit  # log length after erasing G


def grow(old,new,pulses):
    if not pulses:
        return mx(old,new)
    a=old.add(pulses) if old else None
    b=new.round(pulses) if new else None
    return mx(a,b)


def initial(t: Row,y: Row,exact=False):
    """No return to the head. Box it and process the private low target."""
    v=Limit(log_head(y),exact,exact)
    q=m=ZERO
    g=None
    for j in range(2,len(t)+1):
        z=measure(t[:j],2,y,exact)
        h=z.tags.exp().close() if z.tags else None
        m=grow(m,z.size.close(),h)
        g=grow(g,z.gaps.close() if z.gaps else None,h)
        if h:q=q.add(h)
        if t[j-1][1]==1:
            q=q.add(ONE_L)
            m=m.add(ONE_L)
            assert g
            g=g.add(ONE_L)
    return Registers(q,mx(g,v),mx(m,v))


def passive(t,r,i,L,reg):
    """After the first return, a passive suffix sees only the first head."""
    u=t[r:i]
    assert all((not f or f>r) and g<=1 for f,g in u)
    k=max((j for j,(f,g) in enumerate(u,1) if g),default=0)
    for j,(f,g) in enumerate(u,1):
        if r<f<=r+k:k=j
    if k:
        block=tuple(Item(f-r if f else 0,None if g else ZERO,not f, None)
                    for f,g in u[:k])
        def act(a,full):
            vals=block if full else tuple(Item(f,w,False,None) for f,w,_,_ in block)
            return mx(a,fee(vals,a,L,a))
        reg=Registers(act(reg.tags,False),act(reg.gaps,False),act(reg.size,True))
    if k<len(u):
        from free_unary import normalize
        n=normalize(tuple((f-r-k if f else 0,0) for f,g in u[k:]))
        reg=reg._replace(size=mx(reg.size,Limit(log_head(n))))
    return reg


def price(t,w,y,fixed):
    """H and mu in the active-step formula, with head tending to y."""
    if t[-1]==(1,0):
        return ONE_L,ZERO
    assert w==head(w) and w>ONE and t[-1][1]!=1,(t,w)
    v=measure(t,2,y)
    z=v.tags.exp() if v.tags else ZERO
    g=v.gaps or ZERO
    h=mx(Limit(w),z)
    if fixed:
        if g.value>=y:h=mx(h,g)
        return Limit(h.value),Limit(v.size.value)
    if g.value>y or (g.value==y and g.outer):
        h=mx(h,g)
    elif g.value==y and h.value<y:
        # Distinguish reset packets with a positive internal target
        # from the log of a string of ordinary letters.
        probe=omega(plus(z.value,omega(ONE)))
        assert z.value<probe<y and log_head(probe)<probe
        a=measure(t,2,probe).gaps
        if a and a.value>=probe:h=mx(h,g)
    return h.close(),v.size.close()


def registers(t: Row,y: Row,exact=False):
    """All active steps are ordinary in the first-colour calculation."""
    active=changes(t)
    assert active[-1]==len(t) and len(active)>1
    r=active[1]-1
    a=initial(t[:r],y,exact)
    d=Limit(log_head(y),exact,exact)
    v=()
    for j in active[1:]:
        l=d.add(Limit(v))
        if j>r+1:a=passive(t,r,j-1,l,a)
        u=log_head(red(t[:j]))
        w=diff(v,u)
        l=d.add(Limit(u))
        h,m=price(t[:j],w,l.exp().value,l.outer)
        a=Registers(a.tags.add(h),a.gaps.add(h),grow(a.size,m,h))
        r=j
        v=u
    return a


class Data(NamedTuple):
    x: Row
    reg: Registers
    h: Row
    check: bool


@lru_cache(8192)
def compute(t: Row,x=ONE):
    if len(t)<2 or t[1][0] or last(t)!=len(t) or not (s:=profile(t)):return
    if any(o.level(v) for r,v,_ in s):
        return
    a=raise_seed(s)
    assert o.cmp(a.formal,FIRST)<0
    y=a.apply(x)
    if log_head(red(t))>y:return
    z=registers(t,y)
    g=z.gaps.value
    h=max(y,z.tags.exp().value,g)
    # If G is no more frequent than D, pay for every G as another
    # terminal tag. Otherwise use the global estimate in the gap lemma.
    ok=head(h)==h and (g<=z.tags.value or product_bound(g,y)<=h)
    assert ok,(t,x,y,z,h)
    return Data(y,z,h,ok)


def solve(p: Row,b=2,x=None,previous=None):
    if b==2:x=ONE
    if not x or not previous or not (t:=inner(p,b)) or not p[b-1][0]:return
    v=compute(t,x)
    if v and v.check:
        m=v.reg.size.value
        n=omega(max(plus(log_head(previous),v.h),rounded(m,v.h)))
        return Answer(n,v.x)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    from free_solver import normalize
    if (n:=normalize(p[:-1])) and (v:=solve(p,previous=n.answer)):
        print('N',fmt(v.n))
        print('X',fmt(v.x))
    else:
        print('OUTSIDE')
