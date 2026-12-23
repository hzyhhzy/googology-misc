"""Continuous iteration of the next-epsilon operation at arbitrary BMS arguments."""
from __future__ import annotations
from functools import lru_cache

from arithmetic import head, kernel, units, times_power, next_epsilon, translate
from parents import Row, standard, expand, diagonal, control, fmt, parse


def lift(e: Row,h: int) -> Row:
    if not e or len(e[0])==h:
        return e
    if len(e[0])>h:
        raise ValueError('cannot reduce the height of the exponent')
    return tuple(c+(0,)*(h-len(c)) for c in e)


def program(k: Row,e: Row, *, keep_roots=False) -> Row:
    """Encode e applications starting at 1 or an epsilon number k."""
    h=len(k[0])
    if h<2:
        raise ValueError('epsilon iteration requires at least two rows')
    g=(1,1)+(0,)*(h-2)
    q=list(k)
    for a in units(lift(e,h)):
        if len(a)==1:
            q.append(g)
        elif not keep_roots and all(not any(c[1:]) for c in a):
            t=len(q)
            q.append(g)
            q.extend(translate(a[1:],t))
        else:
            t=len(q)
            q.extend((a[0],g))
            q.extend(tuple(v+t+(v>1) if v else 0 for v in c) for c in a[1:])
    return tuple(q)


@lru_cache(4096)
def at_kernel(k: Row,e: Row) -> Row:
    from marked_fast import solve
    q=program(k,e)
    return q if standard(q) else solve(q).answer


def iterate(x: Row,e: Row) -> Row:
    """Start at a positive standard x, with e standard and at most its height."""
    if not x:
        raise ValueError('expected a positive base')
    if not e:
        return x
    return at_kernel(kernel(head(x)),lift(e,len(x[0])))


def ceiling_step(x: Row,y: Row) -> Row:
    """Least e with iterate(x,e)>=y using strict increase and continuity."""
    if x>=y:
        return ()
    z=y
    while True:
        if iterate(x,z)==y:
            return z
        if not control(z[-1]):
            t=z[:-1]
            if iterate(x,t)<y:
                return z
            z=t
            continue
        # Descend to the first adequate child. It exists by continuity.
        lo=-1
        hi=0
        while iterate(x,expand(z,hi))<y:
            lo,hi=hi,2*hi+1
        while lo+1<hi:
            m=(lo+hi)//2
            if iterate(x,expand(z,m))<y:
                lo=m
            else:
                hi=m
        z=expand(z,hi)


def index(y: Row) -> Row:
    """Inverse of e -> iterate(1,e) on 1 and the epsilon numbers."""
    if not y or len(y[0])<2 or kernel(head(y))!=y:
        raise ValueError('expected an epsilon number or 1')
    x=diagonal(len(y[0]),1)
    e=ceiling_step(x,y)
    assert iterate(x,e)==y
    return e


def mixed(x: Row,d: Row,e: Row) -> Row:
    """Supremum over bounded shuffles of <d products by omega and <e epsilon steps.

    d may be 0, otherwise d and e are infinite additive principal ordinals.
    """
    if not e:
        return times_power(x,d)
    base=iterate(x,e)
    if d<=base:
        return base
    y=times_power(x,d)
    if kernel(head(y))==y:
        j=index(y)
        if list(units(j))[-1]>=e:
            return y
    return iterate(y,e)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('start')
    cli.add_argument('steps',nargs='?')
    a=cli.parse_args()
    x=parse(a.start)
    assert standard(x)
    if a.steps is not None:
        e=parse(a.steps)
        assert standard(e)
        print(fmt(iterate(x,e)))
    else:
        print(fmt(index(x)))
