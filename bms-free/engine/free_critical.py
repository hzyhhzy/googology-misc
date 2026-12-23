"""The first local high growth which stops exactly at the formal base.

Compute two projections: ordinary marks M, and completed productive uses Z
of the initial interval. See free-critical.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from arithmetic import plus,times_power,log_head
from free_bms import Row,parse,fmt,validate
from free_colour import (Position,maximum,lg,count,pairs,syntax,spans,play,
                         schedule,Lim,omega,rounded,L,O,EMPTY,tail)
from free_events import atom,join,test_frame,has_tick,MARK
from free_fan import o,KAPPA
from free_forest import Tree
from free_late import boundary
from free_open_high import lift,difference
from free_open_nested import ONE
from free_response import counts,packet
from free_single import layer
from free_stable import BASE,BASE_ORD,total
from free_loose import group,fill
import free_stable
from parents import standard


class Events(NamedTuple):
    n: Row=()
    gamma: Row|None=None


def units_log(x):
    """log of the number of copies of the initial packet, x = BASE * copies."""
    return o.encode(difference(BASE_ORD,o.read_standard(log_head(x))))


def exposed(x,v):
    """Count Z when this layer's own low head is made a mark."""
    a=units_log(x)
    if not a:
        # A literal Z contributed by a marked initial packet is already
        # present. Use this case only for a conditional initial test.
        return plus(ONE,v.n)
    core,rest=(),v.n
    if v.gamma is not None:
        core=omega(v.gamma)
        rest=o.encode(difference(o.read_standard(core),o.read_standard(v.n)))
    return plus(max(core,omega(a)),rest)


def crossing(block,i,old_m):
    """Has an earlier false test turned true on a new low cut?

    Called only for cut 0, with no earlier Z in the merged part. An
    earlier dynamic copy with a positive internal target then had no
    M in its body. It may have had an M tail.
    """
    seq=[(0,EMPTY)]
    if not any(not z and f for f,z,m in block[:i-1]):
        return False
    for j,(f,z,mark) in enumerate(block[:i-1],1):
        v=atom(f) if f else MARK if mark else EMPTY
        if not z:
            if f:
                v=test_frame(f,v)
            if old_m:
                v=join(v,MARK)
            v=join(v,atom(0))
        seq.append((j,v))
    seq.append((i,atom(block[i-1].f)))
    return has_tick(seq)


def charge(block,m,x,gm,events):
    """Log of the number of literal Z's added by one connected interval."""
    stack=[(0,False,None)]
    b=lg(events.n)
    for i,cut,w,z in schedule(tuple(a.slot() for a in block),Lim(log_head(x))):
        if cut==i:
            flag=block[i-1].mark
            val=None
            if z is None:
                val=maximum(b,units_log(x)) if flag else b
                flag=flag or m
            stack.append((i,flag,val))
            continue
        active=False
        value=None
        while stack and stack[-1][0]>=cut:
            start,m0,a0=stack.pop()
            active=active or m0
            value=maximum(value,a0)
        assert start==cut
        theta=omega(w.value)
        if value is not None:
            value=plus(value,theta)
        elif active and cut==0 and z is not False and crossing(block,i,m):
            value=theta
        if z is None:
            if active or gm is not None:
                value=maximum(value,theta if x>BASE else ())
            if events.gamma is not None:
                value=maximum(value,rounded(events.gamma,theta))
            value=maximum(value,b)
            active=active or m
        stack.append((cut,active,value))
    assert len(stack)==1 and stack[0][0]==0
    return stack[0][2]


def cost(u,blocks,x):
    d=count(u,L)
    cost=d
    lx=Lim(log_head(times_power(x,d)),not d)
    for k in u.letters-{L,O}:
        block=blocks[k]
        freq=Lim(log_head(count(u,k)))
        alt=Lim(log_head(pairs(u,k))) if d else None
        for i,cut,w,z in schedule(tuple(p.slot() for p in block),lx):
            if cut==0:
                factor=freq
            elif d and cut<i and z is None:
                factor=alt
            else:
                continue
            cost=max(cost,omega(w.add(factor).value))
    return cost


def loop(u,blocks,x,gm,v,marked):
    d=count(u,L)
    keys=u.letters-{L,O}
    seed=lg(v.n)
    if not d and not keys:
        return v
    if d:
        if not keys:
            return Events(times_power(v.n,d),plus(seed,d)) if v.n else Events()
        for k in keys:
            for f,z,mark in blocks[k]:
                if z is None:
                    if mark:
                        seed=maximum(seed,units_log(x))
                    elif f and marked:
                        seed=maximum(seed,())
    else:
        for k in keys:
            seed=maximum(seed,charge(blocks[k],marked,x,gm,v))
    if seed is None:
        return Events()
    a=plus(seed,cost(u,blocks,x))
    if d:
        return Events(omega(a),a)
    return Events(plus(v.n,omega(a)),v.gamma)


def replay(u,blocks,old,v):
    todo=[u]
    while todo:
        t=todo.pop()
        if t is EMPTY:
            continue
        if t.kind=='join':
            todo.extend(reversed(t.data))
            continue
        _,(n,x,gm)=old
        new=play(t,blocks,old)
        if t.kind=='ideal':
            v=loop(t,blocks,x,gm,v,bool(new.state.n))
        else:
            k=t.data[0]
            if k==L:
                if v.n:
                    v=Events(times_power(v.n,ONE),plus(log_head(v.n),ONE))
            elif k!=O:
                a=charge(blocks[k],bool(n),x,gm,v)
                if a is not None:
                    v=Events(plus(v.n,omega(a)),v.gamma)
        old=new
    return old,v


@lru_cache(8192)
def events(p,b,j):
    t=Tree(b,len(p),())
    s=Tree(b,j,())
    old=packet(p[:j],s,BASE)
    assert old.state.x==BASE
    marked=bool(old.state.n)
    v=Events(ONE) if marked else Events()
    c=group(p,t,BASE)
    h=j-b
    local=(Position(0,old,False),)+tuple(
        Position(f if f<=1 else f-h,z,m) for f,z,m in c[h+1:])
    idx=spans(tuple(a.slot() for a in local))
    assert idx is not None
    u,blocks=syntax(local,idx)
    new,v=replay(u,blocks,old,v)
    y=exposed(new.state.x,v) if not marked and p[b-1][0]==1 else v.n
    return lift(o.read_standard(y),BASE_ORD)


def trace(p: Row,b=2):
    edge=boundary(p,b)
    if not edge or edge[1]!=BASE:
        return
    j=edge[0]
    tag=layer(p[:j],Tree(b,j,())).exact
    assert o.cmp(tag,KAPPA)>0
    raw=val=z=()
    out=[]
    for i in range(j,len(p)+1):
        c=counts(p[:i],Tree(b,i,()))
        h=events(p[:i],b,j)
        r=difference(raw,c.raw)
        a=difference(val,c.formal)
        e=difference(z,h)
        assert len(r)<=1 and len(a)<=1 and len(e)<=1 and bool(r)==bool(a)
        assert o.cmp(e,a)<=0
        v=o.maximum(a,o.mul(tag,o.log(e))) if e else a
        assert o.cmp(o.support(v,1),o.eps(c.raw))<=0
        out.append((r,v,i==j or p[i-1][1]==1,a,e))
        raw,val,z=c.raw,c.formal,h
    return j,tag,tuple(out)


@lru_cache(8192)
def profile(p: Row,b=2):
    if t:=trace(p,b):
        return tuple(a[:3] for a in t[2])


def red(p: Row,b=2,x=None):
    if b==2:
        x=ONE
    if x and (steps:=profile(p,b)):
        return o.encode(free_stable.play(steps,o.read_standard(x)))


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or not x or not (y:=red(p,b,x)):
        return
    if red(fill(p,b),b,x)!=y:
        return
    a=total(n,x,y)
    assert standard(a) and a>=y
    return a


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if t:=trace(p):
        print('T',o.show(t[1]))
        for i,(r,v,s,a,e) in enumerate(t[2],t[0]):
            print(i,'raw',o.show(r),'M',o.show(a),'Z',o.show(e),'value',o.show(v))
        print('X',fmt(red(p)))
        n=solve(p)
        print('N',fmt(n) if n else 'UNKNOWN')
    else:
        print('OUTSIDE')
