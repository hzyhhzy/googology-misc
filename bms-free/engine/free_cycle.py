"""One more level above the finite register calculation.

All copies of the final controller are scanned at once. The set of
generated tokens is finite. A persistent active cycle drives the rank
cofinally to epsilon_0; a quiet tail becomes an ordinary omega power.
"""
from __future__ import annotations
from typing import NamedTuple
from free_bms import *
from free_scan import Word, EMPTY, run, closure, action, bad, atom, join, length
from free_words import substitute, ideal


def attach(w: Word) -> Word:
    """Negative labels of a copied block denote positions in the previous block."""
    return substitute(w,lambda c:atom(tuple(abs(x) for x in c)))


class Update(NamedTuple):
    previous: Word
    full: Word
    delta: Word
    stable: bool


def update(p: Row,start: int,z0: Column,prefix: Word,delta: Word) -> Update | None:
    stable=True
    new=EMPTY
    for i in range(len(p),start-1,-1):
        z=z0 if i==start else p[i-1]
        if bad(i,prefix) or bad(i,delta):
            return
        support=prefix.letters|delta.letters
        variants=closure((z,),tuple(r for t in support if (r:=action(i,t)) is not None))
        base={v:atom(v) for v in variants}
        before=run(prefix,base,lambda t:action(i,t))
        after,inc=run(delta,before,lambda t:action(i,t),increments=True)
        if not delta.letters<=prefix.letters or any(before[v].letters!=after[v].letters for v in base):
            stable=False
        prefix,new,delta=before[z],after[z],inc[z]
    return Update(prefix,new,delta,stable)


class Report(NamedTuple):
    answer: Row
    reason: str
    turns: int


def solve(p: Row, *, limit=None) -> Report | None:
    h=validate(p)
    if not p or h<2 or not (m:=control(p[-1])):
        return
    u=p[-1][m-1]
    seam=tuple(-x if x>=u else x for x in p[-1][:m-1])+p[u-1][m-1:]
    q=p[:-1]
    initial=update(q,u,seam,EMPTY,EMPTY)
    if initial is None:
        return
    y,d=EMPTY,initial.previous
    history=set()
    count=0
    while limit is None or count<limit:
        now,inc=attach(y),attach(d)
        main=update(q,1,p[0],now,inc)
        if main is None:
            return
        if not any(x<0 for t in d.letters for x in t):
            # All later increments are the same open word.
            last=update(q,1,p[0],now,ideal([(inc,((0,),(1,)))]))
            if last is None:
                return
            rank=length(last.full)
            return Report(tuple((x,)+(0,)*(h-1) for (x,) in rank),'quiet',count+1)
        more=update(q,u,seam,now,inc)
        if more is None:
            return
        if main.stable and more.stable:
            if d.letters in history:
                return Report(((0,)*h,(1,1)+(0,)*(h-2)),'cycle',count+1)
            history.add(d.letters)
        else:
            history.clear()
        y=join(y,d)
        d=more.delta
        count+=1
    return None


def normalize(p: Row) -> Row | None:
    z=solve(p)
    return z.answer if z else None


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    args=cli.parse_args()
    q=solve(parse(' '.join(args.columns)))
    print('UNKNOWN' if q is None else (matrix_text(q.answer),q.reason,q.turns))
