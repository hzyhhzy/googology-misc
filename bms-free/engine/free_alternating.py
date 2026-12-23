"""Limit of alternating (0,i,i) and (j,j,0) columns, optional low edges."""
from __future__ import annotations
from free_bms import Row,compact_rows,parse,validate,fmt
from free_endpoint import project
from free_peel import reduce


def alternating(p: Row):
    if len(p)<3 or len(p)%2==0 or len(p[0])!=3:return False
    if p[0]!=(0,0,0):return False
    for i,(f,g,h) in enumerate(p[1:],2):
        if i%2==0:
            if (f,g,h)!=(0,i-1,i-1):return False
        elif f not in (0,i-1) or g!=i-1 or h!=(i-2 if i==len(p) else 0):
            return False
    return True


def ceiling(n: int):
    if n<3 or n%2==0:raise ValueError('odd length n >= 3 required')
    return ((0,0,0),)+tuple((0,i-1,i-1) if i%2==0 else (i-1,i-1,i-2 if i==n else 0)
                           for i in range(2,n+1))


def simple(p: Row):
    """Only O and (j,0),(j,j) acting on O."""
    return all((not f and not g) or (f and g in (0,f) and p[f-1]==(0,0))
               for f,g in p)


def ceiling_term(q: Row):
    """q is a term of a ceiling. Expose its strict upper bound below zeta_0."""
    assert len(q)%2==0 and ceiling(len(q)+1)[:-1]==q
    s=project(q,2,frozenset(range(1,len(q),2))).result
    t,ok=reduce(s)
    assert ok and simple(t)
    return t


def solve(p: Row):
    if p and (alternating(p) or alternating(compact_rows(p))):
        h=len(p[0])
        return tuple(c+(0,)*(h-2) for c in ((0,0),(1,1),(2,1)))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    a=solve(p)
    print(fmt(a) if a else 'OUTSIDE')
