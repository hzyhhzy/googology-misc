"""Intrinsic order test for BM4 at any finite height.

Uses original BM4 parent addresses, NOT numerical columns. Unlike
parents.standard, this routine never builds diagonal matrices or expansions.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, depths, natural, validate


class Violation(NamedTuple):
    row: int       # 0 = siblings, otherwise the row of the ancestor path
    earlier: int   # 1-based
    later: int


def ends(p: Row):
    """Inclusive last column of each row-1 rooted subtree."""
    last=list(range(len(p)+1))
    for i in range(len(p),0,-1):
        j=p[i-1][0]
        last[j]=max(last[j],last[i])
    return last


def relative(p: Row,i: int,end: int):
    """Internal addresses map to offsets >=0, external ones stay in order below 0."""
    n=len(p)
    return tuple(tuple(y-i if y>=i else y-n-1 for y in c) for c in p[i:end])


def violations(p: Row,*,check=True):
    """Local obstructions, in order of column and then row."""
    n=len(p)
    if not n:
        return None
    h=len(p[0])
    if check:
        validate(p)
        if natural(depths(p))!=p:
            raise ValueError('expected original BM4 in parent addresses')
    last=ends(p)
    before=[0]*(n+1)
    # Descendants are built lazily, only on a tie of suffix addresses.
    tails={}
    def tree(v):
        if v not in tails:
            tails[v]=relative(p,v,last[v])
        return tails[v]
    for i,c in enumerate(p,1):
        for r in range(h):
            if r==0:
                u=before[c[0]]
                before[c[0]]=i
            else:
                u=c[r-1]
                while u and p[u-1][r]>c[r]:
                    u=p[u-1][r-1]
                if u and p[u-1][r]!=c[r]:
                    continue
            if u:
                a,b=p[u-1][r+1:],c[r+1:]
                if a<b or a==b and tree(u)<tree(i):
                    yield Violation(r,u,i)


def first_violation(p: Row,*,check=True):
    """Return the first local obstruction, or None for a standard table."""
    return next(violations(p,check=check),None)


def canonical(p: Row,*,check=True):
    return first_violation(p,check=check) is None


if __name__=='__main__':
    import argparse
    from ordinary import to_parents
    from parents import parse
    parser=argparse.ArgumentParser(description='Check ordinary numerical BM4 via its local order rules')
    parser.add_argument('columns',nargs='+')
    args=parser.parse_args()
    w=first_violation(to_parents(parse(' '.join(args.columns))))
    print('standard' if w is None else w)
