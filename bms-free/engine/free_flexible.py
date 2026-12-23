"""Two-row fans with individually addressable two-colour packets.

A packet exports the head count, the marked count through the last head,
and its remaining marked tail. Its word here is just a representative for
computing these three quantities. See free-flexible.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache

from arithmetic import head,log_head,plus,concat,units
from free_bms import Row,validate,parse,fmt
from free_fan_length import State,ONE,omega,rounded
from free_open_nested import ROOT,GREY,Packet,copies
from free_colour import Position,packet,start,tail
from free_words import ideal,join,selected
from free_weighted import scan,growth,finish


def factor(colour,n):
    """Split off a multiplicatively indecomposable final factor."""
    assert n>ONE and head(n)==n
    *pre,t=units(log_head(n))
    return copies(colour,omega(concat(*pre))),omega(t)


def core(x,gamma=None,rest=()):
    if gamma is None:
        v=copies(ROOT,x)
    else:
        v=ideal((factor(ROOT,x),factor(GREY,omega(gamma))))
    return packet(join(v,copies(GREY,rest)),gamma)


def canonical(value):
    return core(value.state.x,value.state.gamma,tail(value))


def unmarked(c):
    """Retain the same controller weights but erase every other colour."""
    return tuple(Position(f,start(z.state.x) if z else None,False) for f,z,m in c)


def evaluate(c):
    """First compute all head counts, then the marked profile at each pulse."""
    pulses,x=scan(c)
    j=1
    active=c[0].data
    blank=None
    for pulse in pulses[1:]:
        i,b,y=pulse
        before=finish(c[:i-1],j,active)
        assert before.state.x<y
        end=c[i-1].data
        a=None
        if before.state.n:
            seed,cost=growth(c,pulse,before.state.n)
            a=plus(seed,cost)
        if end and end.state.gamma is not None:
            # A single fresh marked letter just before this low packet.
            # It affects no head count and none of the frequencies.
            if blank is None:
                blank=unmarked(c)
            seed,cost=growth(blank,pulse,ONE)
            assert not seed or seed<cost
            new=rounded(end.state.gamma,cost)
            a=max(a or (),new)
        active=core(y,a,tail(end) if end else ())
        j=i
    out=finish(c,j,active)
    assert out.state.x==x
    return canonical(out)


def length(v):
    return selected(v.word,lambda _:True,2)


def full(v):
    """Convert a projection on all non-head origins into the full length state."""
    n,x,gamma=v.state
    return State(length(v),x,max(log_head(x),gamma or ()))


def profile(z):
    """Given only the full state, drop grey core letters when its length is x."""
    n,x,gamma=z
    h=omega(gamma)
    assert x<=h<=n and head(x)==x
    rest=n if head(n)>h else concat(*list(units(n))[1:])
    assert plus(h,rest)==n
    return core(x,gamma if h>x else None,rest)


def chunks(p: Row):
    """An internal block may have arbitrary empty low slots, and only its
    first position may be referenced outside. No crossing high edges there.
    """
    if not p or len(p[0])!=2:
        return
    n=len(p)
    last={}
    for i,c in enumerate(p,1):
        for a in c:
            if a:
                last[a]=i
    ends={n+1:0}
    for a in range(n,0,-1):
        g=p[a-1][1]
        if g>1:
            continue
        if a+1 in ends:
            ends[a]=a
            continue
        if g:
            continue
        m=a
        for j in range(a+1,n+int(a>1)):
            f,t=p[j-1]
            if 0<f<a or 0<t<a:
                break
            m=max(m,last.get(j,0))
            if m<=j and j+1 in ends:
                ends[a]=j
                break
    if 1 not in ends:
        return
    out=[]
    i=1
    while i<=n:
        out.append((i,ends[i]))
        i=ends[i]+1
    return tuple(out)


def pack(p,parts,read):
    """read(q) returns the full (n,x,gamma) state of a shorter isolated q."""
    index={0:0}
    out=[]
    for k,(i,t) in enumerate(parts,1):
        f,g=p[i-1]
        index[i]=k
        if i==t:
            z=start(ONE) if not g else None
        else:
            q=ONE+tuple(tuple(x-i+1 if x else 0 for x in col) for col in p[i:t])
            if not (u:=read(q)):
                return
            z=profile(u)
        out.append(Position(index[f],z,i>1 and not f))
    return tuple(out)


@lru_cache(8192)
def tree(p):
    if not (parts:=chunks(p)):
        return
    if c:=pack(p,parts,tree):
        return full(evaluate(c))


def solve(p,read=None):
    if not (parts:=chunks(p)):
        return
    if read is None:
        return tree(p)
    if c:=pack(p,parts,read):
        return full(evaluate(c))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    z=solve(p)
    if z:
        for label,v in zip(('N','X','gamma'),z):
            print(label,fmt(v))
    else:
        print('OUTSIDE')
