"""Restart a controller even in the interior of a table under an explicit cut test."""
from __future__ import annotations
from free_bms import *


def allowed(p: Row,i: int) -> bool:
    if not 1<i<=len(p):
        return False
    c=p[i-1]
    m=control(c)
    if m<2 or c[m-2]>=c[m-1]:
        return False
    u=c[m-1]
    return not any(u<x<=i or x==u and r>m for t in p[i:] for r,x in enumerate(t,1))


def apply(p: Row,i: int) -> Row:
    if not allowed(p,i):
        raise ValueError("the controller or the interior of its block is still exposed")
    q=restart(p[:i])
    return q+tuple(move(c,i+1,len(q)-i) for c in p[i:])


def options(p: Row):
    for i in range(len(p)-1,1,-1):
        if allowed(p,i):
            yield apply(p,i),f"private({i})"
