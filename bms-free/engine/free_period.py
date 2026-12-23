"""Arithmetic for repeated blocks with a single old external address (column one)."""
from __future__ import annotations
from free_bms import *
from arithmetic import plus, times_power


def elementary(block: Row,first: int) -> tuple[str,...] | None:
    """Return a program of rank and root-count operations.

    The extra two-row instruction (0,t) after a column with high parent 1
    has terms appending (0,1)^k. Condition on incoming links is checked
    within this entire block before treating it as a single instruction.
    """
    out=[]
    for i,c in enumerate(block,first):
        if not any(c):
            out.append('0')
        elif max(c)==1 and sum(c)==1:
            out.append('L' if c[0] else 'H')
        elif c[0]==1 and sum(c[1:])==1:
            out.append('G')
        elif len(c)==2 and c==(0,i-1) and i>first and block[i-1-first][1]==1:
            # Only valid as the last operation. Earlier occurrences must
            # not be turned into standalone programs without a separate proof.
            if i!=first+len(block)-1:
                return
            out.append('Homega')
        else:
            return
    return tuple(out)


def pattern(p: Row):
    """If all positive-index terms consist of full repeated operations."""
    if not p or not (m:=control(p[-1])):
        return
    u=p[-1][m-1]
    if u<2:
        return
    if any(a>=u for a in p[-1][:m-1]):
        return
    # Check actual translated block 1. Its external targets are 0,1
    # and all later copies have the same program.
    return elementary(expand(p,1)[len(p)-1:],len(p))


def limit_kind(pattern):
    if not pattern:
        return
    if 'G' in pattern:
        return 'star'
    if 'Homega' in pattern:
        return 'higher'
    if 'H' in pattern or 'L' in pattern:
        return 'power'
    return 'sum'


def simple(n: Row,kind: str) -> Row:
    h=len(n[0])
    w=((0,)*h,(1,)+(0,)*(h-1))
    if kind=='sum':
        return plus(n,w)
    if kind=='power':
        return times_power(n,w)
    if kind=='higher':
        return times_power(n,w+(w[1],))
    raise ValueError(kind)
