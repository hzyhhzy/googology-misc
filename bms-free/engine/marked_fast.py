"""Shorter route for arbitrary marked parent tables, all indices 1-based.

The fast phase keeps no private intervals and can introduce more separators.
Its finite budget is a performance choice. If exhausted, discard the state
and use marked_core on the original. No timeout is interpreted as equality.
"""
from __future__ import annotations

from collections import Counter
from typing import NamedTuple

from parents import Row, matrix_text, parse, relative, standard, validate
from ordinary_general import locate, step
from ordinary_total import normalize
from marked_batch import projected
from marked_context import replace as context
from marked_core import Result, solve as core
from marked_follow import replace as follow
from marked_gap import crossing
from marked_high import skip, raise_skip
from marked_prefix import ordinary, attach_front
from marked_rebase import replace as rebase
from marked_return import simple
from marked_spans import fence
from marked_witness import at_skip


class Move(NamedTuple):
    kind:str
    result:Row


def change(p:Row,*,check:int|None=None,batch=True):
    hit=locate(p)
    if not hit:return
    x=hit[0]
    if ordinary(p[:x]):
        op=step(p[:x])
        assert op and op.x==x
        if check is not None:assert op.check(p[:x],check)
        z=attach_front(p,op,check=check)
        if batch:
            more=projected(z,op,check=check)
            if more and more.result>p:return Move('batch-'+z.kind,more.result)
        return Move(z.kind,z.result)
    gp=crossing(p,x)
    if gp:
        if check is not None:gp.verify(p,check)
        return Move('gap-'+gp.kind,gp.result)
    a=skip(p,x)
    r,b=a.r,a.b
    mode=a.level(p)
    if mode=='high':
        z=raise_skip(p,a,check=check)
        return Move(z.kind,z.result)
    if p[x-1][0]==b:
        if mode=='tight':
            q=simple(p,a,check=check)
        else:
            q=p[:b-1]+(a.high,)+relative(p[x:],x+1,b+1)
            if check is not None:
                from marked_criticalize import factor
                z=raise_skip(p,a,check=check)
                assert z.result==factor(q[:b],check=check)+relative(q[b:],b+1,b+2)
        return Move('direct',q)
    y=p[:x-1]+(p[x-1][:r-1]+p[b-1][r-1:],)
    if standard(y):
        for name,rule in (('context',context),('rebase',rebase),('follow',follow)):
            z=rule(p,x,check=check)
            if z:return Move(name+'-'+z.kind,z.result)
    else:
        proj=at_skip(p,a,check=check)
        if proj:return Move('witness-'+proj.front.kind,proj.result)
        if mode=='tight':
            op=step(y)
            sep=fence(p,op.a,op.s+1)
            assert sep
            if check is not None:sep.verify(p,check)
            return Move('prepare',sep.result)
    z=raise_skip(p,a,check=check)
    assert z
    return Move(z.kind,z.result)


def attempt(p:Row,*,limit=4096,width=1024,check=None,trace=False,batch=True):
    """Return None when the short route reaches its time/space guard."""
    validate(p)
    if limit<0 or width<0 or check is not None and check<0:
        raise ValueError('expected nonnegative budget and check index')
    ct=Counter()
    peak=n=len(p)
    seen=set()
    for j in range(limit+1):
        if ordinary(p):
            q=normalize(p,check=check is not None,k=check or 0)
            assert standard(q)
            return Result(q,j,n,peak,dict(ct))
        if j>=limit or peak>width or p in seen:return
        seen.add(p)
        kind,q=change(p,check=check,batch=batch)
        assert kind=='prepare' or q>p
        validate(q)
        ct[kind]+=1
        p=q
        peak=max(peak,len(p))
        if trace:print(j+1,kind,matrix_text(q),flush=True)


def solve(p:Row,*,quick=4096,width=1024,check=None,trace=False,limit=None,batch=True):
    out=attempt(p,limit=quick,width=width,check=check,trace=trace,batch=batch)
    if out:return out
    if trace:print('restart from input',matrix_text(p),flush=True)
    return core(p,limit=limit,check=check,trace=trace)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    cli.add_argument('--quick',type=int,default=4096,help='fast phase move budget')
    cli.add_argument('--width',type=int,default=1024,help='fast phase width budget')
    cli.add_argument('--limit',type=int,help='optional core move budget')
    cli.add_argument('--single',action='store_true',help='disable extensions by connected prefixes')
    cli.add_argument('--stats',action='store_true')
    cli.add_argument('--trace',action='store_true')
    args=cli.parse_args()
    if not __debug__:cli.error('run with assertions enabled')
    try:
        z=solve(parse(' '.join(args.columns)),quick=args.quick,width=args.width,
                check=args.check,trace=args.trace,limit=args.limit,batch=not args.single)
    except (RuntimeError,ValueError) as err:
        cli.error(str(err))
    if args.stats:print('steps',z.steps,'initial',z.initial,'peak',z.widest,z.counts)
    print(matrix_text(z.answer))
