"""Preserve rank while filling a missing first-row edge or lowering a redundant row."""
from __future__ import annotations
from typing import NamedTuple
from free_bms import *


class Fill(NamedTuple):
    start: int
    witness: int
    row: int

    def find(self,p: Row) -> int:
        t,w,r=self
        if not 1<t<w<=len(p) or not 1<r<=len(p[0]):
            return 0
        b,c=p[t-1],p[w-1]
        if b[0] or c[r-1]!=t:
            return 0
        if any(x and x!=y for x,y in zip(b[1:r-1],c[1:r-1])):
            return 0
        a=c[0]
        while a>=t:
            a=p[a-1][0]
        return a

    def apply(self,p: Row) -> Row:
        return set_low(p,self.start,self.find(p))


class Before(NamedTuple):
    start: int

    def find(self,p: Row) -> int:
        t=self.start
        if not 1<t<len(p) or len(p[0])<2:
            return 0
        v,w=p[t-1:t+1]
        a,b=w[:2]
        if not 0<a<=b<t or v[0]:
            return 0
        if any(v[1:]) and not (len(v)==2 and v[1]==p[b-1][1]):
            return 0
        return a

    def apply(self,p: Row) -> Row:
        return set_low(p,self.start,self.find(p))


def set_low(p: Row,t: int,a: int) -> Row:
    if not 0<a<t or p[t-1][0]:
        raise ValueError('invalid fill')
    return p[:t-1]+((a,)+p[t-1][1:],)+p[t:]


def choices(p: Row):
    for w,c in enumerate(p,1):
        for r,t in enumerate(c[1:],2):
            item=Fill(t,w,r)
            if item.find(p):
                yield item
        item=Before(w-1)
        if item.find(p):
            yield item


def complete(p: Row) -> Row:
    while (x:=next(choices(p),None)):
        p=x.apply(p)
    return p


def redundant(p: Row):
    """Two-row suffixes with no high use of the column being lowered."""
    if not p or len(p[0])!=2:
        return
    targets={g for f,g in p if g}
    mismatch=set()
    for a,t in reversed(p):
        while t and a!=p[t-1][0]:
            mismatch.add(t)
            t=p[t-1][1]
    # A mismatch anywhere below a high target excludes all its ancestors.
    for i in range(len(p),0,-1):
        if i in mismatch and p[i-1][1]:
            mismatch.add(p[i-1][1])
    for i,(a,t) in enumerate(p,1):
        if t and i not in targets and t not in mismatch:
            yield i


def lower(p: Row,i: int) -> Row:
    if i not in redundant(p):
        raise ValueError('not a redundant high row')
    return p[:i-1]+((p[i-1][-1],0),)+p[i:]


def reduce(p: Row) -> Row:
    while (i:=next(redundant(p),None)):
        p=lower(p,i)
    return p


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    args=cli.parse_args()
    p=parse(' '.join(args.columns))
    validate(p)
    print(matrix_text(reduce(complete(p))))
