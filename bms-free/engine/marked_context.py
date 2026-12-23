"""An equirank move at a critical marked return with a later context.

The first non-nearest parent is the last positive entry of column x.
We accept a standard T-lowering or the weaker seam in marked_weakseam.
See marked-context.zh-CN.md for the exact restrictions on incoming edges.
Absolute parents, 1-based rows and columns.
"""
from __future__ import annotations

from typing import NamedTuple

from parents import (Row, control, lower, matrix_text, parse, relative,
                     standard, validate)
from marked_high import Skip, skip
from marked_prefix import ordinary
from marked_return import first_child, simple, exact
from marked_linked import Decision, choose, constant
from marked_block import sealed
from marked_block_high import isolate
from marked_spans import repeat, spans, repeat_check
from ordinary_general import locate


class Rewrite(NamedTuple):
    info:Skip
    v:int
    decision:Decision|None
    left:Row
    front:Row
    result:Row

    @property
    def kind(self):
        d=self.decision
        if d is None:return 'direct'
        if d.best!=len(d.parts)-1:return 'left'
        return 'forest' if d.power else 'right'

    @property
    def last(self):
        return self.decision.parts[-1]

    def verify(self,p:Row,k:int=1):
        from marked_context_check import check
        return check(p,self,k)


def outside(p:Row,a:Skip,v:int) -> bool:
    """The first active child of u has no edge to u strictly above r."""
    return not any(a.u in c[a.r:] for c in p[v-1:a.x])


def replace(p:Row,x:int|None=None,*,check:int|None=None):
    """None means that this theorem does not apply."""
    if check is not None:
        validate(p)
        if check<0:raise ValueError('negative verification index')
    if x is None:
        hit=locate(p)
        if not hit:return
        x=hit[0]
    if not 2<=x<=len(p) or control(p[x-1])<2:return
    prefix=p[:x]
    if ordinary(prefix) or not standard(prefix[:-1]):return
    a=skip(p,x)
    if not a:return
    weak=a.level(p)=='seam'
    if weak:
        from marked_weakseam import qualifying
        cuts=qualifying(p,a)
        if not cuts:return
    elif a.level(p)!='tight' or not standard(lower(prefix)):return
    u,b,r=a.u,a.b,a.r
    v=first_child(p,b,u)
    short=p[:b-1]+(a.high,)
    if p[x-1][0]==b:
        if weak:
            out=short+relative(p[x:],x+1,b+1)
            if check is not None:
                from marked_high import raise_skip
                from marked_criticalize import factor
                t=raise_skip(p,a,check=check)
                assert t.result==factor(short,check=check)+relative(p[x:],x+1,b+2)
                validate(out)
        else:out=simple(p,a,check=check)
        return Rewrite(a,v,None,(),short,out)
    if weak:
        from marked_linked import choose_by_cuts
        d=choose_by_cuts(prefix,cuts,check=check,weak=True)
    else:d=choose(prefix,check=check)
    unit=p[:x-1]+(constant(u,r,len(p[0])),)
    left=max((unit,*(s.result for s in d.parts[:-1])))
    last=d.parts[-1]
    assert last.i==b and last.j==x
    assert (last.result>left)==(d.best==len(d.parts)-1)
    assert exact(unit,left) and all(exact(s.result,left) for s in d.parts[:-1])
    q=short
    if last.result>left:
        raw=last.representative()[x-1:]
        q+=relative(raw,x,b+1)
    out=q+relative(p[x:],x+1,len(q)+1)
    assert out>p and len(out)<=len(p)+int(last.protected)
    op=Rewrite(a,v,d,left,q,out)
    if check is not None:
        assert op.verify(p,check)
    return op


class Shift(NamedTuple):
    kind:str
    start:int
    anchor:int          # b in the second copy
    end:int             # last column of the second copy
    full:Row
    result:Row


def release(p:Row,op:Rewrite,*,output=False,check:int|None=None):
    """Move later references away from the path starting at v.

    The first copy stays in place. Each exposed secondary copy is
    shortened at its own b position. The same calculation on either
    side must give identical later material, up to renumbering.
    """
    a=op.info
    v,b,u,r=op.v,a.b,a.u,a.r
    boundaries=[(v,2)]
    if not outside(p,a,v):
        boundaries.append((u,r+2))
    if output:
        p=op.result
    x=len(op.front) if output else a.x
    assert sealed(p,b,x,r)
    for w,s in boundaries:
        if not sealed(p,w,x):
            t,l=next((i,j) for i,j in spans(p,w) if i<=x<=j)
            assert w<t<=b and x<l and (w==v or t<=v)
            if check is not None:
                assert repeat_check(p,t,x,l,check)
            z=repeat(p,t,x,l)
            d=x+1-t
            b1=b+d
            x1=x+d
            assert z[:x]==p[:x]
            assert sealed(z,b1,x1,r)
            m=z[b1-1][:r-1]+a.high[r-1:]
            p=z[:b1-1]+(m,)+relative(z[x1:],x1+1,b1+1)
            yield Shift('repeat' if w==v else 'deep',t,b1,x1,z,p)
        assert sealed(p,w,x)
        sep=isolate(p,w,x,s)
        if sep:
            if check is not None:sep.verify(p,check)
            z=sep.result
            d=x+1-w
            b1=b+d
            x1=x+d
            assert sealed(z,b1,x1,r)
            m=z[b1-1][:r-1]+(x+1 if w==u else u,)+a.high[r:]
            p=z[:b1-1]+(m,)+relative(z[x1:],x1+1,b1+1)
            yield Shift('duplicate' if w==v else 'high',w,b1,x1,z,p)
        assert sealed(p,w,x,s-1)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    cli.add_argument('--trace',action='store_true')
    opt=cli.parse_args()
    try:
        z=parse(' '.join(opt.columns))
        validate(z)
        move=replace(z,check=opt.check)
    except ValueError as err:
        cli.error(str(err))
    if move is None:
        print('not applicable')
        raise SystemExit(1)
    if opt.trace:
        print(move.kind,'u v b x',move.info.u,move.v,move.info.b,move.info.x)
        if move.decision:
            print('before',matrix_text(move.left[move.info.x-1:]))
            print('last',matrix_text(move.decision.parts[-1].result[move.info.x-1:]))
    print(matrix_text(move.result))
