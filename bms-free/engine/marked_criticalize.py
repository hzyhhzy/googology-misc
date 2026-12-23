"""Move a last-control defect to the standard boundary, in arbitrary height.

Input and result use absolute parent positions. The input must have control
>= 2 and an ordinary T-predecessor. The result has standard T-predecessor.
It may still have one non-nearest parent. See marked-criticalize.zh-CN.md.
"""
from __future__ import annotations

from typing import NamedTuple

from parents import (Row, chain, control, covers, expand, lower, matrix_text,
                     parse, relative, standard, validate)
from ordinary_general import locate, project_gate
from ordinary_separate import separated
from ordinary_total import Invariant, Words, fits_width
from marked_high import raise_skip, skip
from marked_prefix import ordinary, ordinary_front
from marked_spans import prepare


def factor(p:Row, *, check:int|None=None) -> Row:
    """Same rank. No assumption on standardness or nearest parents."""
    if not p or (r:=control(p[-1]))<2:
        raise ValueError("expected last control at least 2")
    n=len(p)
    z=lower(p)+((n,)*(r-1)+p[-1][r-1:],)
    if check is not None:
        validate(p)
        validate(z)
        assert check>=0
        u=p[-1][r-1]
        w=n-u
        assert covers(p,z,(*range(1,n),n+1))
        pos=(*range(1,u),*(u+2*j*w+d for j in range(check+1)
                           for d in range(w+1)))
        assert covers(expand(z,check),expand(p,2*check+1),pos)
    return z


def dummy(z:Row) -> Row:
    """Suppress precisely the last control. Retain the child of Y."""
    r=control(z[-1])
    return z[:-1]+(z[-1][:r-1]+(0,)*(len(z[0])-r+1),)


def shape(z:Row,r:int):
    y=len(z)-1
    if not (y>=2 and control(z[-1])==r and z[-1][:r-1]==(y,)*(r-1)):
        return False
    u=z[-1][r-1]
    return (0<u<y and u in chain(z,y,r-2)
            and z[u-1][r-1]==z[y-1][r-1] and ordinary(z[:-1]))


class Reduction(NamedTuple):
    result:Row
    phase:str
    moves:int
    resets:int
    peak:int

    @property
    def kind(self):
        return 'ordinary' if ordinary(self.result) else 'critical'


def _run(p:Row,r:int,*,quick:int|None,check:int|None,trace:bool,limit:int|None):
    fast=quick is not None
    phase='quick' if fast else 'reference'
    z=factor(p,check=check)
    exponent=len(p)*max(1,len(p[0])-1)
    moves=resets=0
    inv=words=None
    if not fast:
        z=prepare(z,verify=check is not None,k=check or 0)
        assert len(z)<=exponent+1
        if check is not None:
            assert shape(z,r) and separated(z)
            inv=Invariant.initial(z)  # actual incoming edge, even in dummy mode
            words=Words(z)
    peak=len(z)
    if trace:print(phase,matrix_text(z))
    while True:
        y=len(z)-1
        u=z[-1][r-1]
        if check is not None:
            validate(z)
            assert shape(z,r)
            if inv is not None:
                inv.check(dummy(z))
                assert inv.limits[u-1]>=r and inv.frozen[u-1]<y
                assert all(inv.frozen[i-1]<y for i in range(1,y))
                words.check(dummy(z))
        hit=locate(z[:-1])
        if not hit and z[y-1][r-1:]==z[u-1][r-1:]:
            out=z[:y-1]+(z[y-1][:r-1]+z[-1][r-1:],)
            if check is not None:
                validate(out)
                assert factor(out,check=check)==z and standard(lower(out))
                if not ordinary(out):
                    a=skip(out,y)
                    assert a and a.r==r and a.level(out)=='tight'
            return Reduction(out,phase,moves,resets,peak)
        if fast and moves>=quick:
            return
        if limit is not None and moves>=limit:
            raise RuntimeError(f"rewrite budget {limit} exceeded")
        if not hit:
            a=skip(z,y+1)
            assert a and a.b==y and a.r==r and a.level(z)=='seam'
            op=raise_skip(z,a,check=check)
            new=op.result
            resets+=1
        elif fast:
            op=ordinary_front(z,hit[0],check=check)
            new=op.result
        else:
            d=dummy(z)
            op=project_gate(d,hit,fixed=True)
            assert not op.separation and op.start<=y
            assert op.s==1 or op.a!=u or op.s>=r
            if op.s>1:
                assert not any(op.a in c[op.s:] for c in z[op.start-1:])
            new=op.q+relative(z[op.start-1:],op.start,len(op.q)+1)
            if check is not None:
                assert op.check(d,check,fixed=True) and dummy(new)==op.result
                inv=inv.after(op)
                words.after(op)
        assert new>z
        if fast and (not fits_width(len(new),exponent) or not shape(new,r)):
            return
        z=new
        moves+=1
        peak=max(peak,len(z))
        if trace:print(op.kind,matrix_text(z))


def reduce_last(p:Row,*,quick:int=64,check:int|None=None,trace=False,limit:int|None=None):
    """Use quick=0 for the proof route. An explicit limit is for testing only."""
    validate(p)
    if quick<0 or (limit is not None and limit<0) or (check is not None and check<0):
        raise ValueError("negative budget or expansion index")
    if not p or (r:=control(p[-1]))<2 or not ordinary(z:=lower(p)):
        raise ValueError("expected last control >= 2 and an ordinary T-predecessor")
    if standard(z):
        return Reduction(p,'input',0,0,len(p))
    if quick:
        out=_run(p,r,quick=quick,check=check,trace=trace,limit=limit)
        if out:
            return out
    return _run(p,r,quick=None,check=check,trace=trace,limit=limit)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--reference',action='store_true')
    cli.add_argument('--check',type=int)
    cli.add_argument('--trace',action='store_true')
    cli.add_argument('--limit',type=int)
    args=cli.parse_args()
    val=reduce_last(parse(' '.join(args.columns)),quick=0 if args.reference else 64,
                    check=args.check,trace=args.trace,limit=args.limit)
    print(val.kind,val.phase,'rewrites',val.moves,'resets',val.resets,'peak',val.peak)
    print('result',matrix_text(val.result))
    print('standard T',matrix_text(lower(val.result)))
