"""Cantor normal forms below epsilon-zero with nested cofinal parameters.

A coefficient stores the degree index and the integer coefficients of an
affine function of natural variables in reverse order. Inner variables
tend to infinity first. Python tuple comparison is the eventual order.
No choice of a finite numerical cutoff is involved.
"""
from __future__ import annotations
from functools import lru_cache
from arithmetic import exp_omega,plus,log_head,units
from free_bms import Row

Coefficient=tuple[int,tuple[int,...]]
Ordinal=tuple[tuple["Ordinal",Coefficient],...]
UNIT=(0,(1,))
ZERO: Ordinal=()
ONE: Ordinal=((ZERO,UNIT),)
OMEGA: Ordinal=((ONE,UNIT),)


def variable(t: int) -> Coefficient:
    if t<=0:raise ValueError("positive index required")
    return (t,(1,)+(0,)*t)


def add_coeff(x: Coefficient,y: Coefficient) -> Coefficient:
    if x[0]<y[0]:x,y=y,x
    n=x[0]-y[0]
    return x[0],x[1][:n]+tuple(a+b for a,b in zip(x[1][n:],y[1]))


def omega(x: Ordinal) -> Ordinal:
    return ((x,UNIT),)


def log(x: Ordinal) -> Ordinal:
    if not x:raise ValueError("logarithm of zero")
    return x[0][0]


def lead(x: Ordinal) -> Ordinal:
    return omega(log(x)) if x else ZERO


def add(x: Ordinal,y: Ordinal) -> Ordinal:
    if not x or not y:return x or y
    a,b=y[0]
    n=len(x)
    while n and x[n-1][0]<a:n-=1
    if n and x[n-1][0]==a:
        return x[:n-1]+((a,add_coeff(x[n-1][1],b)),)+y[1:]
    return x[:n]+y


def mul_power(x: Ordinal,y: Ordinal) -> Ordinal:
    return omega(add(log(x),y)) if x and y else x


def rounded(x: Ordinal,h: Ordinal) -> Ordinal:
    """Round x up to the next left multiple of the principal h."""
    assert h and h==lead(h)
    for i,(a,_) in enumerate(x):
        if a<log(h):return add(x[:i],h)
    return x


def predecessor(x: Ordinal) -> Ordinal:
    if not x or x[-1][0]:raise ValueError("expected a successor")
    return drop_one(x)


def drop_one(x: Ordinal) -> Ordinal:
    """Remove one occurrence of the final principal term."""
    a,b=x[-1]
    if b==UNIT:return x[:-1]
    assert b>UNIT
    return x[:-1]+((a,add_coeff(b,(0,(-1,)))),)


def approach(x: Ordinal,t: int) -> Ordinal:
    """A cofinal value, or the largest predecessor for a successor."""
    if not x:raise ValueError("empty interval")
    a=x[-1][0]
    if not a:return predecessor(x)
    rest=drop_one(x)
    if not a[-1][0]:
        return add(rest,((predecessor(a),variable(t)),))
    return add(rest,omega(approach(a,t)))


@lru_cache(32768)
def limit(x: Ordinal,t: int) -> tuple[Ordinal,bool]:
    """Return the supremum at the innermost variable and eventual constancy."""
    for i,(a,b) in enumerate(x):
        u,same=limit(a,t)
        if not same:return add(x[:i],omega(u)),False
        assert b[0]<=t
        if b[0]==t:return add(x[:i],omega(add(a,ONE))),False
    return x,True


def sup(x: Ordinal,t: int) -> Ordinal:
    return limit(x,t)[0]


def gap_bound(v: Ordinal,w: Ordinal,t: int) -> Ordinal:
    """Sup of (a+3) w over a<v. The nonzero w is an infinite principal."""
    if not v:return w
    assert v>ONE and w>=OMEGA and lead(w)==w
    x=log(v)
    if v!=lead(v):return omega(add(x,log(w)))
    return sup(omega(add(approach(x,t),log(w))),t)


@lru_cache(16384)
def encode(x: Ordinal,h=2) -> Row:
    """Closed normal form only."""
    out=()
    for a,(degree,b) in x:
        if degree:raise ValueError('free limit parameter')
        block=exp_omega(encode(a,h),h)
        for _ in range(b[0]):out=plus(out,block)
    return out


@lru_cache(16384)
def decode(p: Row) -> Ordinal:
    if any(any(c[1:]) for c in p):raise ValueError('not below epsilon-zero')
    x=ZERO
    for term in units(p):x=add(x,omega(decode(log_head(term))))
    return x


def show(x: Ordinal) -> str:
    def coefficient(k):
        d,b=k
        if not d:return str(b[0])
        terms=[str(t)+('*n'+str(d-i) if i<d else '') for i,t in enumerate(b) if t]
        return '('+'+'.join(terms).replace('+-','-')+')'
    def term(a,b):
        if not a:return coefficient(b)
        v='w' if a==ONE else 'w^('+show(a)+')'
        return v if b==UNIT else v+'*'+coefficient(b)
    return '+'.join(term(a,b) for a,b in x) or '0'
