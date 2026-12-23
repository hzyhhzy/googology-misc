"""An arbitrary positive marked suffix as an operation on a root's colour.

The signature is exact. A nonzero pivot is tested at its own epsilon
rather than approximated by extrapolating over base cases.
"""
from __future__ import annotations
from functools import lru_cache
from typing import NamedTuple
from free_fan import o
from free_bms import Row,marked,parse,fmt,validate
from parents import standard
from arithmetic import times_power,times,log_head


ONE=((0,0),)


def glue(a: Row,p: Row) -> Row:
    """p is written with a single dummy root 1."""
    return a+tuple(tuple(v+len(a)-1 if v>1 else v for v in c) for c in p[1:])


def index(x: tuple) -> tuple:
    e=o.eps(x)
    return e[0].body if e else ()


def phi(z: tuple,x: tuple):
    """Given Q with E0(Q) legal, form E0(P_e(x)+Q)."""
    assert z
    return (o._term(0,o.add(index(x),z)),)


@lru_cache(4096)
def value(p: Row):
    from marked_fast import solve
    return solve(p).answer


@lru_cache(8192)
def key(p: Row):
    """Certify a pure index increment for every principal starting count."""
    if not marked(p) or not all(f for f,g in p[1:]) or not any(g==1 for f,g in p):
        return
    a=value(p)
    r=o.read_standard(a)
    if r!=o.eps(r):
        return
    z=index(r)
    y=o.read_standard(value(glue(a,p)))
    if y==phi(z,r):
        return z


def on(p: Row) -> Row:
    """p with a new first column and its old first column now (1,1)."""
    return ONE+((1,1),)+tuple(tuple(v+1 if v else 0 for v in c) for c in p[1:])


class Answer(NamedTuple):
    n: Row
    x: Row


def root(p: Row,n: Row,x: Row):
    """Apply p[2..] directly to a prefix with data n,x."""
    if not marked(p) or not all(f for f,g in p[1:]):
        return
    a=value(glue(x,p))
    return Answer(scale(n,x,a),a)


def scale(n: Row,x: Row,y: Row):
    r=o.read_standard(x)
    t=o.read_standard(y)
    from free_open_high import difference
    return times_power(n,o.encode(difference(o.log(r),o.log(t))))


def off(p: Row,n: Row,x: Row):
    """Attach p at a new column (0,1), leaving the outer first colour alone."""
    if not marked(p) or not all(f for f,g in p[1:]):
        return
    y=value(glue(x,p))
    theta=scale(ONE,x,y)
    return Answer(times_power(n,theta),x)


def local(p: Row,b: int):
    if not (1<b<=len(p)) or len(p[0])!=2:
        return
    if any(1<u<b for c in p[b-1:] for u in c):
        return
    return ONE+tuple(tuple(u-b+2 if u>=b else u for u in c) for c in p[b-1:])


def solve(p: Row,b=2,n=None,x=None):
    if b==2:
        n=x=ONE
    if not n or not x:
        return
    q=local(p,b)
    if not q:
        return
    if q[1]==(0,1) and all(f>=2 and g!=1 for f,g in q[2:]):
        t=ONE+tuple((f-1,g-1 if g else 0) for f,g in q[2:])
        return off(t,n,x)
    return root(q,n,x)


if __name__=='__main__':
    from sys import argv
    q=parse(' '.join(argv[1:]))
    validate(q)
    v=solve(q)
    print((fmt(v.n),fmt(v.x)) if v else 'OUTSIDE')
