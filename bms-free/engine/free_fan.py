"""Read the first-root count of every two-row table with all high targets at 1.

The physical low pointer is unrestricted, including 0. The computation
uses a single formal regular ordinal. See free-fan.zh-CN.md.
"""
from __future__ import annotations
from dataclasses import dataclass
from importlib import import_module
from pathlib import Path
from typing import NamedTuple
import sys

from free_bms import Row, parse, fmt, validate
from parents import standard

_parent=str(Path(__file__).resolve().parents[1])
if _parent not in sys.path:
    sys.path.insert(0,_parent)
o=import_module("bms-two-row.tower_ordinals")
KAPPA=o.regular(1)


def fan(p: Row) -> bool:
    return bool(p) and len(p[0])==2 and all(g<=1 for f,g in p)


class Sweep:
    """Low-only transfinite word counts, from an old prefix into an incoming packet."""

    def __init__(self):
        self.cells={}

    def enter(self,i: int,target: int,weight: tuple,*,rigid=True):
        token={target:weight} if target and weight else {}
        carry=token
        for t in reversed(self.cells):
            state=self.cells[t]
            if t in carry:
                inc=carry[t]
                carry={v:o.mul(c,inc) for v,c in state.items()}
                self.cells[t]=carry
            elif carry:
                for v,c in carry.items():
                    state[v]=o.add(state.get(v,()),c)
        if rigid:
            self.cells[i]=token.copy()
        return carry.get(1,())


@dataclass(frozen=True)
class Effect:
    x: tuple
    alpha: tuple
    raw: tuple

    def red(self):
        return o.encode(self.x)

    def high(self):
        return bool(o.level(self.alpha))


class Entry(NamedTuple):
    low: int
    high: bool=False
    weight: tuple=o.ONE
    band: bool=False


def steps(items):
    """Generalized proof interface. No later pointer may address a band."""
    actual,opened=Sweep(),Sweep()
    x=o.ONE
    for i,(f,g,w,band) in enumerate(items,2):
        if not 0<=f<i or f>1 and f not in actual.cells:
            raise ValueError("missing rigid address")
        if (not band and w!=o.ONE) or (band and (g or o.level(w))):
            raise ValueError("only low bands can have an ordinal weight")
        r=actual.enter(i,f,w,rigid=not band)
        a=opened.enter(i,f,KAPPA if g else w,rigid=not band)
        assert bool(a)==bool(r)
        if not o.level(a):
            assert a==r
            x=o.mul(x,a)
        else:
            # A physical high action takes a strict step even at an
            # epsilon weight exposed for the first time in an old band.
            base=o.maximum(x,o.eps(r)) if g else x
            x=o.collapse(base,a,1,r,verify=True)
        yield Effect(x,a,r)


def trace(p: Row) -> tuple[Effect,...]:
    validate(p)
    if not fan(p):
        raise ValueError("expected a nonempty two-row input with high targets at 1")
    return (Effect(o.ONE,(),()),*steps(Entry(f,bool(g)) for f,g in p[1:]))


def red(p: Row) -> Row:
    return trace(p)[-1].red() if p else ()


def closed(p: Row) -> Row | None:
    if not fan(p):
        return
    last=trace(p)[-1]
    if last.high():
        n=last.red()
        assert standard(n)
        return n


def islands(p: Row):
    """Intervals with no low exits and with low entries only to the first column."""
    for a in range(2,len(p)+1):
        for b in range(a,len(p)+1):
            if any(0<f<a for f,g in p[a-1:b]):
                break
            if not any(a<f<=b for f,g in p[b:]):
                yield a,b


def partition(p: Row):
    """p starts with column one. Cover all remaining internal high actions."""
    if not fan(p):
        raise ValueError("not a root fan")
    ends={}
    for a,b in islands(p):
        if any(g and f for f,g in p[a-1:b]):
            ends[a]=b
    out=[]
    t=2
    while t<=len(p):
        u=ends.get(t,t)
        if u==t and all(p[t-1]):
            return
        out.append((t,u))
        t=u+1
    return out


if __name__=='__main__':
    p=parse(' '.join(sys.argv[1:]))
    for c,v in zip(p,trace(p)):
        print(c,'increment',o.show(v.alpha),'red',fmt(v.red()))
    print('closed',fmt(t) if (t:=closed(p)) else '-')
