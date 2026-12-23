"""Test against the limit of the first omega epsilon steps above Lambda_h.

Cases below it reduce to one row fewer and ordinary ordinal arithmetic.
See epsilon-omega.zh-CN.md. The ordinal of the limit itself has a short name.
"""
from __future__ import annotations
from typing import NamedTuple
from functools import lru_cache
from parents import Row, parse, fmt, validate, diagonal, standard, expand
from partial import sub
from words import letter, length, EMPTY
from segments import colour_two
from bands import substitute
import epsilon
import rootcore as core


def boundary(h: int):
    if h<2:
        raise ValueError('at least two rows required')
    if h==2:
        return diagonal(h,2)+((2,0),)
    return epsilon.boundary(h)+((3,)+(0,)*(h-1),)


def split(a: Row):
    if not a:
        return core.Rule('empty')
    if not any(c[-1] for c in a):
        return core.Rule('lower')
    if not any(c[-1] for c in a[:-1]):
        from partial import components
        if len(components(a))==2:
            return core.Rule('peak')
    return core.split(a)


def large(a: Row):
    stack=[a]
    while stack:
        r=split(stack.pop())
        if r.name=='limit':
            return True
        if r.right:
            stack.append(r.right)
        if r.left:
            stack.append(r.left)
    return False


def compare(a: Row):
    if not a:
        return -1
    if validate(a)<2:
        raise ValueError('at least two rows required')
    if not large(a):
        return -1
    return int(large(expand(a,2)))


class Witness(NamedTuple):
    first: int
    last: int
    peak: int
    high: int
    replay: tuple[int,int] | None


def witness(a: Row):
    """Direct positional criterion. None for replay means use row >=3 at last."""
    for i in range(3,len(a)+1):
        for t in range(1,i-1):
            if not any(c[-1]>=t for c in a[t:i-1]):
                continue
            w=core.high_witness(a[:i],t)
            if not w:
                continue
            z=sub(a,t-1,i)
            rep=next(((v,j) for v in range(t,i-1)
                     if (j:=core.high_witness(a[:i],v,earlier=True))),None)
            if not rep and t not in a[i-1][2:]:
                continue
            e=next((q+t-1 for q in epsilon.exposed(z) if q+t-1<i),None)
            if e:
                return Witness(t,i,e,w,rep)
    return None


def colours(a: Row,lower=None):
    if not a:
        return EMPTY
    h=validate(a)
    if h==1:
        return colour_two(a)

    @lru_cache(None)
    def visit(x):
        r=split(x)
        if r.name=='limit':
            return None
        if r.name=='peak':
            return core.palette(x,diagonal(h,2))
        if r.name=='lower':
            y=tuple(c[:-1] for c in x)
            w=(lower(y) if lower else
               colour_two(y) if h<=3 else colours(y))
            if w is None:
                return None
            return substitute(w,{i:letter(i,h) for i in w.counts},h)
        return core.combine(x,r,visit)
    return visit(a)


def normalize(a: Row,lower=None):
    if not a:
        return ()
    h=validate(a)
    if h<2:
        return length(colour_two(a))
    result=compare(a)
    if result>0:
        return None
    if result==0:
        return boundary(h)
    w=colours(a,lower)
    if w is None:
        return None
    z=length(w)
    assert standard(z) and z<boundary(h)
    return z


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+')
    p.add_argument('--witness',action='store_true')
    args=p.parse_args()
    a=parse(' '.join(args.columns))
    v=compare(a)
    print('rank',{-1:'<',0:'=',1:'>'}[v],'|'+fmt(boundary(len(a[0])))+'|')
    if args.witness:
        print('witness',witness(a))
        if v>0:
            print('witness in [2]',witness(expand(a,2)))
    b=normalize(a)
    print('UNKNOWN' if b is None else fmt(b))
