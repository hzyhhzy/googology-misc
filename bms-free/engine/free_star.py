"""Compute root operations over a readable suffix of ordinal length below epsilon_0."""
from __future__ import annotations
from typing import NamedTuple
from arithmetic import plus, exp_omega, times, times_power, next_epsilon
from free_epsilon import iterate, lift
from free_bms import Column, Row, fmt, parse, validate
from free_scan import relative, Obstruction
from free_words import Word, EMPTY, selected
from parents import diagonal


class Pair(NamedTuple):
    rank: Row
    red: Row


def code(c: Column):
    if max(c)>1:
        return None
    a=sum(c[1:])
    if a>1:
        return None
    return ('OL','HG')[a][c[0]]


def consume(w: Word, state: Pair) -> Pair | None:
    """Read a word with height-one caps and operations O,L,H,G pointing to column one."""
    n,x=state
    h=len(n[0])
    one=diagonal(h,1)
    labels={c:code(c) for c in w.letters}
    if None in labels.values():
        return
    def count(v,S):
        return selected(v,lambda t:labels[t] in S,1)
    todo=[w]
    while todo:
        v=todo.pop()
        if v is EMPTY:
            continue
        if v.kind=='join':
            todo.extend(reversed(v.data))
        elif v.kind=='atom':
            c=labels[v.data[0]]
            if c=='O':
                n=plus(n,one)
            elif c=='G':
                x=next_epsilon(x,h)
                n=times(n,x)
            else:
                n=times_power(n,one)
                if c=='L':
                    x=times_power(x,one)
        else:
            assert v.kind=='ideal'
            if (e:=count(v,'G')):
                x=iterate(x,e)
                n=times(n,x)
                continue
            d=count(v,'LH')
            if not d:
                n=plus(n,lift(count(v,'O'),h))
                continue
            n=times_power(n,lift(d,h))
            x=times_power(x,lift(count(v,'L'),h))
            cap=exp_omega(d)
            for u,k in v.data:
                t=times(count(u,'O'),max(k,cap))
                n=max(n,lift(t,h))
    return Pair(n,x)


def solve(p: Row) -> Pair | None:
    h=validate(p)
    if not p:
        return Pair((),())
    w=relative(p,2)
    if isinstance(w,Obstruction):
        return
    return consume(w,Pair(diagonal(h,1),diagonal(h,1)))


if __name__=='__main__':
    from sys import argv
    v=solve(parse(' '.join(argv[1:])))
    print('UNKNOWN' if v is None else (fmt(v.rank),fmt(v.red)))
