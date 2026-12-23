"""Cofinal values of the local fan head as all outer openings grow to Y.

Only non-epsilon principal openings are needed. The argument of a collapse
is computed at level one; no regular parameter is approximated numerically.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from free_bms import Row,parse,fmt,validate
from free_fan import o,KAPPA
from free_pair import flat,red
from free_limits import Limit


class Bound(NamedTuple):
    value: tuple=()
    closed: bool=True

    def add(self,b):
        if self.closed:
            return Bound(o.add(self.value,b.value),b.closed)
        t=self.value[-1:]
        if o.cmp(b.value,t)<0:
            return self
        return Bound(o.add(self.value[:-1],b.value),b.closed)

    def exp(self):
        return Bound(o.omega(self.value),self.closed)

    def row(self):
        return Limit(o.encode(self.value),self.closed,self.closed)


def bigger(a,b):
    r=o.cmp(a.value,b.value)
    return a if r>0 or r==0 and a.closed else b


def atom(p):
    if not p:
        return ()
    assert o.level(p)==1 and all(t.level for t in p)
    e=o.support(p,1)
    assert not e or o.cmp(e[0].body,p)<0,(p,e)
    return (o._term(0,p),)


def floor(y):
    """Supremum of e(d) for non-epsilon principal d cofinal in y."""
    a=o.eps(y)
    if a!=y:
        return Bound(a)
    p=a[0].body
    if p[-1:]==KAPPA:
        return Bound(atom(p[:-1]))
    return Bound(a,False)


def advance(base,a):
    """Supremum of E0(P_base + a). When base varies P_base can have gaps."""
    p=base.value[0].body if base.value else ()
    if not base.closed:
        if o.cmp(a.value,p[-1:])<0:
            return base
        p=p[:-1]
    return Bound(atom(o.add(p,a.value)),a.closed)


class LogSweep:
    """Only the leading exponents in the ordinary two low sweeps are needed."""
    def __init__(self):
        self.regs={}

    def enter(self,i,f,l):
        if f:
            carry={f:l}
            for j in reversed(self.regs):
                z=self.regs[j]
                if j in carry:
                    w=carry[j].exp()
                    carry={a:b.add(w) for a,b in z.items()}
                    self.regs[j]=carry
                else:
                    for a,b in carry.items():
                        z[a]=bigger(z.get(a,b),b)
        else:
            carry={}
        self.regs[i]={f:l} if f else {}
        return carry.get(1)


class Head(NamedTuple):
    log: Bound
    # True if and only if this position fires a local high pulse.
    pulse: bool
    # At a pulse, True if and only if its value is eventually > d.
    large: bool


@lru_cache(16384)
def heads(p: Row,b: int,y: Row):
    assert flat(p,b)
    top=o.read_standard(y)
    ly=o.log(top)
    assert len(top)==1 and ly and ly[-1:]!=o.ONE
    v=Bound(ly,False)
    c=floor(top)
    current=v if p[b-1][1] else Bound()
    base=c if p[b-1][1] else Bound()
    out=[Head(current,False,False)]
    raw,high=LogSweep(),LogSweep()
    for i,(f,g) in enumerate(p[b:],2):
        l=v if g==1 else Bound()
        a=f-b+1 if f>=b else 0
        t=raw.enter(i,a,l)
        z=high.enter(i,a,Bound(KAPPA) if g==b else l)
        if t is not None and o.cmp(t.value,ly)>=0:
            base=bigger(base,c)
        if z is not None and o.level(z.value):
            base=current=advance(base,z.exp())
            large=o.cmp(current.value,top)>=0
            assert large or current.closed
            out.append(Head(current,True,large))
        else:
            assert t==z
            if t is not None:
                current=current.add(t.exp())
            out.append(Head(current,False,False))
    return tuple(out)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    if (y:=red(p)) and y[1:] and o.log(o.read_standard(y))[-1:]!=o.ONE:
        for i,(a,z,k) in enumerate(heads(p,2,y),2):
            print(i,o.show(a.value),'closed' if a.closed else 'open',
                  'large pulse' if k else 'small pulse' if z else '')
    else:
        print('OUTSIDE')
