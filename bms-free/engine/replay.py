"""One repetition per connected prefix. Exact relative words and subset counts.

resolve(x) is asked only for an irreducible epsilon rank, as in rootcore.split.
It returns the standard parent-address table or None for an unknown case.
"""
from __future__ import annotations
from functools import lru_cache
from parents import Row, validate, diagonal, fmt, parse
from arithmetic import next_epsilon, plus, times_power
from partial import components, sub
from words import letter, join, EMPTY, rename, repeat, length
import rootcore as core


def instructions(a: Row):
    """(kind, left, right, selected) for the last physical column."""
    if not a:
        return 'empty',(),(),()
    if len(a)==1:
        return 'letter',(),(),()
    b=components(a)[-2]
    if b:
        return 'sum',a[:b],sub(a,b,len(a)),()
    stop=core.relative_start(a,1)-1
    if any(1 in c[1:] for c in a[stop:]):
        short=core.compact(a)[0]
        if len(short)<len(a):
            return 'closed',a[:-1],short,()
        low=core.pure_step(a)
        if low:
            return 'epsilon',low,(),()
        return 'limit',(),(),()
    active=tuple(-(i+1) for i,c in enumerate(a[stop:]) if c[0]==1)
    assert active
    return 'repeat',a[:-1],sub(a,stop,len(a)),active


def project(w,selected):
    selected=set(selected)
    # A single pass through the expression gives an ordered subword length.
    # Adding individual counts could lose information about interleaving.
    @lru_cache(None)
    def value(x):
        if x is EMPTY:
            return ()
        if x.kind=='letter':
            z,p=next(iter(x.counts.items()))
            return p if z in selected else ()
        if x.kind=='join':
            return plus(value(x.left),value(x.right))
        return times_power(value(x.left),x.power)
    return value(w)


def combine(a: Row,visit,resolve):
    """One step. visit takes a smaller table and returns a word or None."""
    act,u,v,sel=instructions(a)
    if act=='empty':
        return EMPTY
    if act=='letter':
        return letter(-1,len(a[0]))
    if act=='limit':
        x=resolve(a)
        return core.palette(a,x) if x else None
    f=visit(u)
    if f is None:
        return None
    if act=='epsilon':
        return core.palette(a,next_epsilon(length(f)))
    g=visit(v)
    if g is None:
        return None
    if act=='sum':
        return join(f,rename(g,{j:j-len(u) for j in g.counts}))
    amount=length(g) if act=='closed' else project(g,sel)
    assert amount
    return repeat(f,amount)


def colours(a: Row,resolve):
    validate(a)
    @lru_cache(None)
    def visit(x):
        return combine(x,visit,resolve)
    return visit(a)


def count(a: Row,resolve,selected=None):
    """Count any subset of physical roots, specified by positive addresses."""
    validate(a)
    @lru_cache(None)
    def total(x):
        return visit(x,tuple(i for i,c in enumerate(x,1) if not c[0]))

    @lru_cache(None)
    def visit(x,s):
        if not s:
            return ()
        act,u,v,sel=instructions(x)
        if act=='letter':
            return diagonal(len(x[0]),1)
        if act=='limit':
            return resolve(x)
        if act=='epsilon':
            y=total(u)
            return next_epsilon(y) if y else None
        l=len(u)
        if act=='sum':
            a=visit(u,tuple(i for i in s if i<=l))
            b=visit(v,tuple(i-l for i in s if i>l))
            return plus(a,b) if a is not None and b is not None else None
        a=visit(u,s)
        b=total(v) if act=='closed' else visit(v,tuple(-i for i in sel))
        return times_power(a,b) if a is not None and b else None

    if selected is None:
        return total(a)
    s=tuple(sorted(set(selected)))
    if not all(1<=i<=len(a) and not a[i-1][0] for i in s):
        raise ValueError('only addresses of roots may be selected')
    return visit(a,s)


if __name__=='__main__':
    import argparse
    from certify import Normalizer
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+')
    p.add_argument('--roots',type=int,nargs='*')
    args=p.parse_args()
    t=parse(' '.join(args.columns))
    engine=Normalizer()
    y=count(t,engine.scalar,args.roots)
    print(fmt(y) if y is not None else 'UNKNOWN')
