"""Append a flat two-row layer to any prefix with known length and colours.

A covers 1..b-1. All new pointers into A go to 1, and new high pointers
can only go to 1 or b. The resulting state can be used as A again.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import plus,log_head,head,units
from parents import standard
from free_activity import last
from free_bms import Row,parse,validate,fmt
from free_colour import Position,start,tail
from free_fan_length import ONE,State,omega
from free_flat import Packet,low_tail
from free_flexible import evaluate,profile,core,length,full
from free_pair import red,flat
from free_flow_length import active
from free_separate import diff,read
from free_unary import normalize as unary_nf


def detached(p,b,a):
    """No low pointer back into A. Open high returns to an independent dummy."""
    outer=profile(a)
    body=core(a.x,outer.state.gamma)
    one=start(ONE)
    addr={0:0}
    projected=[]
    all_letters=[]
    n=ONE
    before=old=()

    def put(f,mark,z):
        nonlocal old,before,n
        projected.append(Position(f,start(z.state.x) if z else None,mark))
        all_letters.append(Position(f,z,len(all_letters)>0 and not f))
        m=evaluate(tuple(projected)).state.n
        v=length(evaluate(tuple(all_letters)))
        n=read(n,diff(old,m),diff(before,v))
        old,before=m,v

    for i,(f,g) in enumerate(p[b-1:],b):
        addr[i]=len(projected)+1
        if g==1:
            put(addr[f],False,body)
            # A mixed packet can have a long passive suffix. Split it off
            # before reading its private low instruction.
            for s in units(tail(outer)):
                put(0,False,start(s))
            put(0,True,one)
        else:
            put(addr[f],False,None if g else one)
    extra=n if any(g==1 for f,g in p[b-1:]) else before
    return State(plus(a.n,extra),a.x,a.gamma)


@lru_cache(4096)
def packet(t: Row,b,y,m):
    """The copy used by a high cut back to b after the last active step."""
    addr={0:0,1:0}
    tag=[]
    all_letters=[]
    z=profile(State(m,y,log_head(m)))
    assert not tail(z)
    one=start(ONE)
    for i,(f,g) in enumerate(t,b):
        addr[i]=len(tag)+1
        c=None if g==b else one if not g else z
        tag.append(Position(addr[f],None if g==b else start(c.state.x),False))
        all_letters.append(Position(addr[f],c,i>b and not f))
        if g==1 and i<b+len(t)-1:
            tag.append(Position(0,one,True))
            all_letters.append(Position(0,one,True))
    h,x,gamma=evaluate(tuple(tag)).state
    n,x2,e=full(evaluate(tuple(all_letters)))
    assert x==x2 and head(n)==n and n==omega(e)
    assert (h==omega(gamma) if gamma is not None else not h)
    return Packet(log_head(x),e,gamma,t[-1][1]==1)


def passive(p,b,r,z):
    w=tuple((f-r if f else 0,2 if g==b else g) for f,g in p[r:])
    assert all(f>=0 for f,g in w)
    if not any(g for f,g in w):
        out=unary_nf(w)
    else:
        body=None
        if any(g==2 for f,g in w):
            assert p[b-1][0]==1 and not any(f==1 for f,g in p[b:r])
            body=packet(p[b-1:r],b,z.x,z.n)
        out=low_tail(w,z.x,body,z.n)
    return State(plus(z.n,out),z.x,z.gamma)


@lru_cache(16384)
def extend(p: Row,b: int,a: State):
    if len(p)==b-1:
        return a
    if not flat(p,b):return
    r=last(p)
    if r<b:
        v=detached(p,b,a)
    elif r<len(p):
        v=passive(p,b,r,extend(p[:r],b,a))
    else:
        n=active(p,b,a.x,extend(p[:-1],b,a).n)
        v=State(n,red(p,b,a.x),log_head(n))
    assert v.n and standard(v.n) and v.n>=v.x and a.n<v.n and a.x<=v.x,(p,b,a,v)
    return v


@lru_cache(16384)
def state(p: Row):
    """A sequence of successive layers, with a common first column."""
    if not p or len(p[0])!=2:return
    if p==ONE:return State(ONE,ONE,())
    for b in range(2,len(p)+1):
        if flat(p,b) and (a:=state(p[:b-1])):
            return extend(p,b,a)


def solve(p: Row):
    validate(p)
    if not p:return ()
    if v:=state(p):return v.n


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if a:=state(p):
        for k,t in zip(('N','X','gamma'),a):
            print(k,fmt(t) if t else 0)
    else:print('OUTSIDE')
