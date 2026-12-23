"""Selected low-zero origins on arbitrary successive flat two-row layers.

Only the marked component of a mixed opening is retained. The first
low zero can be added at the end. See free-band-colours.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple

from arithmetic import plus,head,units,log_head,times,times_power
from free_activity import last
from free_bms import Row,parse,fmt,validate
from free_colour import Position,start,tail
from free_fan_length import ONE,omega,rounded
from free_flexible import evaluate,core,length
from free_flow_length import cost
from free_flows import relative
from free_pair import flat,red
from free_separate import diff
from parents import standard


class Colour(NamedTuple):
    n: Row            # selected non-head letters only
    x: Row            # first colour
    gamma: Row|None   # log selected count through the last first colour

    @property
    def state(self):
        return self

    def packet(self):
        return core(self.x,self.gamma,tail(self))


class Layer:
    """Two fan projections sharing the same physical positions."""
    def __init__(self,dummy=False):
        self.c=[]
        self.d=[]
        self.addr={0:0}
        self.keep=False
        self.current=()
        self.old=()
        self.tags=()
        if dummy:self.put(0,False,False)

    def put(self,f,mark=False,tag=False,colour=start(ONE),tags=start(ONE)):
        if not self.c:
            self.keep=mark
            mark=False
        self.c.append(Position(f,colour,mark))
        self.d.append(Position(f,tags,tag))

    def input(self,i,f,mark,packet,tags):
        self.addr[i]=len(self.c)+1
        self.put(self.addr[f],mark,False,packet,tags)

    def state(self):
        return evaluate(tuple(self.c)),evaluate(tuple(self.d))

    def emit(self):
        c,d=self.state()
        z=length(c) if self.keep else c.state.n
        y=d.state.n
        add=diff(self.old,z)
        pulses=diff(self.tags,y)
        self.tags,self.old=y,z
        n=self.current
        if not pulses:
            n=plus(n,add)
        elif pulses==ONE:
            assert not add
            if n:n=times_power(n,ONE)
        elif n or add:
            assert head(pulses)==pulses and head(add)==add
            n=omega(max(plus(log_head(n),pulses) if n else (),
                        rounded(log_head(add),pulses) if add else ()))
        self.current=n


def secondary(p,b,r,z,marks,top):
    """Copy through the internal high address, before the private low cut."""
    assert p[b-1][0]==1 and not any(f==1 for f,g in p[b:r])
    a=Layer()
    a.addr[1]=0
    for i,(f,g) in enumerate(p[b-1:r],b):
        if g==1:
            a.input(i,f,i in marks,top,start(z.x))
            if i<r:a.put(0,False,True)
        elif g:
            a.input(i,f,i in marks,None,None)
        else:
            a.input(i,f,i in marks,start(ONE),start(ONE))
    c,d=a.state()
    assert not tail(c) and not tail(d) and c.state.x==d.state.x
    return c,d,p[r-1][1]==1


def passive(p,b,r,z,marks):
    """When r<b the whole appended layer is inactive, but may use b."""
    j=max(r,b-1)
    top=core(z.x,z.gamma)
    rest=tail(z)
    double=r>=b and any(g==b for f,g in p[j:])
    if double:
        assert not rest
        c,d,trail=secondary(p,b,r,z,marks,top)
    a=Layer(double)
    for i,(f,g) in enumerate(p[j:],j+1):
        mark=i in marks
        if g==1:
            a.input(i,f,mark,top,start(z.x))
            a.emit()
            for v in units(rest):
                a.put(0,True,False,start(v),start(v))
                a.emit()
            a.put(0,False,True)
        elif g and double:
            a.input(i,f,mark,c,d)
            a.emit()
            if trail:
                a.put(0,False,True)
                a.emit()
            a.put(1)
        elif g:
            assert r<b and g==b
            a.input(i,f,mark,None,None)
        else:
            a.input(i,f,mark,start(ONE),start(ONE))
        a.emit()
    return Colour(plus(z.n,a.current),z.x,z.gamma)


def active(p,b,x,target,marks):
    n=target.n
    y=red(p,b,x)
    f,g=p[-1]
    if f==1 and g!=b:
        if n:n=times(n,y) if g else times_power(n,ONE)
    elif n or len(p) in marks:
        z=cost(p,b,x)
        assert z,(p,b,x,marks)
        m=relative(p,b,y,marks)
        v=rounded(m.value,z.h) if m else ()
        n=omega(max(plus(log_head(n),z.h) if n else z.h,v))
    return Colour(n,y,log_head(n) if n else None)


@lru_cache(16384)
def extend(p,b,a,marks):
    if len(p)==b-1:return a
    r=last(p)
    if r<len(p):
        z=a if r<b else extend(p[:r],b,a,marks)
        u=passive(p,b,r,z,marks)
    else:
        u=active(p,b,a.x,extend(p[:-1],b,a,marks),marks)
    assert u.n>=a.n and u.x>=a.x and standard(u.n)
    return u


@lru_cache(16384)
def state(p,marks):
    if p==ONE:return Colour((),ONE,None)
    for b in range(2,len(p)+1):
        if flat(p,b) and (a:=state(p[:b-1],marks)):
            return extend(p,b,a,marks)


def projection(p,selected):
    if not p:return ()
    if len(p[0])!=2:return
    marks=frozenset(selected)
    if any(not 1<=i<=len(p) or p[i-1][0] for i in marks):
        raise ValueError('select only low zero positions')
    if not marks:return ()
    if z:=state(p,marks-{1}):
        return length(z.packet()) if 1 in marks else z.n


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    for i,(f,g) in enumerate(p,1):
        if not f:
            n=projection(p,{i})
            print(i,fmt(n) if n else 'OUTSIDE')
