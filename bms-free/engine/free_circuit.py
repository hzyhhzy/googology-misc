"""Finite witnesses for rank >= epsilon-zero in unrestricted two-row BMS.

A certificate uses only prefix truncations, genuine finite expansions and
a descending chain of cuts. No normalization routine is called. Failure of
a bounded search is inconclusive. See free-circuit.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from itertools import count
from typing import NamedTuple

from free_bms import Row,expand,fmt,parse,validate
from free_frontier import Cell,earliest,paths


class Certificate(NamedTuple):
    steps: tuple[tuple[int,int],...]  # retain through i, expand with index k
    width: int                        # final prefix through the controller
    chain: tuple[Cell,...]            # (physical source, row), low first


def strip(p: Row,a: int):
    """Cut away the columns before a, dropping external links."""
    return tuple((max(0,f-a+1),max(0,g-a+1)) for f,g in p[a-1:])


def live(p: Row) -> bool:
    """Does the last high cut have a low path back to the same target?"""
    f,g=p[-1]
    if not g or f<g:return False
    q=strip(p[:-1],g)+((f-g+1,0),)
    return earliest(q,len(q)-1)==(1,1)


def direct(p: Row):
    for i,(f,g) in enumerate(p,1):
        if 0<g<=f and live(p[:i]):
            q=strip(p[:i-1],g)+((f-g+1,0),)
            route=paths(q,len(q)-1)[1,1]
            return Certificate((),i,tuple((j+g-1,r) for j,r in route))


def verify(p: Row,w: Certificate) -> bool:
    """Check each address independently, without the closure or search."""
    if validate(p)!=2:return False
    for i,k in w.steps:
        if not 2<=i<=len(p) or k<1 or not any(p[i-1]):return False
        p=expand(p[:i],k)
    b=w.width
    if not 2<=b<=len(p) or not w.chain or w.chain[0]!=(b,1):return False
    g=p[b-1][1]
    if not g:return False
    a,lo=b,1
    for j,r in w.chain:
        if not a<=j<=b or j==b and a!=b:return False
        if not 1<=r<=2 or j==a and r<lo:return False
        t=p[j-1][r-1]
        if not g<=t<a:return False
        a,lo=t,r
    return (a,lo)==(g,1)


def search(p: Row,depth: int=2,copies: int=1):
    """Breadth by depth, no width cutoff. A miss only covers the stated box."""
    if depth<0 or copies<1:raise ValueError("invalid search limits")
    if validate(p)!=2:return None

    @lru_cache(4096)
    def visit(q,d):
        if w:=direct(q):return w
        if not d or not any(f and g for f,g in q):return
        for i in range(len(q),1,-1):
            if not any(q[i-1]):continue
            for k in range(1,copies+1):
                if w:=visit(expand(q[:i],k),d-1):
                    return Certificate(((i,k),)+w.steps,w.width,w.chain)
    try:
        for d in range(depth+1):
            if w:=visit(p,d):
                assert verify(p,w)
                return w
    finally:
        visit.cache_clear()


def enumerate_witness(p: Row):
    """Semi-decision procedure. Halts exactly on tables of rank >= epsilon-zero."""
    if validate(p)!=2:raise ValueError("expected a nonempty two-row table")
    for s in count(1):
        if w:=search(p,s,s):return w


def describe(p: Row,w: Certificate):
    if not verify(p,w):raise ValueError("invalid witness")
    for i,k in w.steps:
        p=expand(p[:i],k)
        yield f"prefix {i}, term {k} -> {fmt(p)}"
    p=p[:w.width]
    yield f"prefix {w.width} -> {fmt(p)}"
    yield f"high {w.width} -> {p[-1][1]}"
    yield "cuts "+" ".join(f"({i},{r})->{p[i-1][r-1]}" for i,r in w.chain)


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("columns",nargs="+")
    cli.add_argument("--depth",type=int,default=3)
    cli.add_argument("--copies",type=int,default=1)
    a=cli.parse_args()
    try:
        p=parse(" ".join(a.columns))
        if validate(p)!=2:cli.error("expected a nonempty two-row table")
        w=search(p,a.depth,a.copies)
        if w:
            print(">= epsilon_0")
            print(*describe(p,w),sep="\n")
        else:print(f"UNKNOWN (depth {a.depth}, copies {a.copies})")
    except ValueError as e:
        cli.error(str(e))
