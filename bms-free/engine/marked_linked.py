"""Terminal critical returns, including links between different segments.

Parent positions are absolute. See marked-linked.zh-CN.md. This module is
for research and checks the structural preconditions before it chooses a
candidate. A segment is first tested at its own position, then at u.
"""
from __future__ import annotations

from typing import NamedTuple

from parents import (Row, control, lower, matrix_text, parse, relative,
                     standard, validate)
from marked_high import skip
from marked_independent import Arm, compact, regular
from marked_prefix import ordinary
from marked_return import first_child, exact, simple
from marked_round import cuts_at
from marked_spans import fence
from marked_criticalize import reduce_last
from ordinary_total import normalize


def reanchor(w:Row,i:int,u:int) -> Row:
    """Only the anchor changes, there are no intervening external parents."""
    return tuple(tuple(u if v==i else v for v in c) for c in w)


def constant(u:int,r:int,h:int):
    return (u,)*r+(0,)*(h-r)


def stored(p:Row,i:int):
    """The full standard background we can obtain before the active tree."""
    r=control(p[-1])
    if i==p[-1][r-1]:return p[:-1]
    # At an ordinary critical return this equals T(p). A weaker seam
    # may instead be used when p passes marked_weakseam's extra tests.
    return p[:-1]+(p[-1][:r-1]+p[i-1][r-1:],)


def section(p:Row,i:int,j:int,*,check:int|None=None):
    """A segment with all its external links. j and all other indices 1-based."""
    n=len(p)
    r=control(p[-1])
    h=len(p[0])
    d=first_child(p,j,i)
    assert d==first_child(p,n,i) or d==j
    protected=any(i in c[r:] for c in p[d-1:])
    z=p
    if protected:
        sep=fence(p,i,r+1)
        assert sep and sep.l==n
        if check is not None:
            sep.verify(p,check)
        z=sep.result
        d=i+1
    t=j+int(protected)
    g=stored(p,i)
    end=z[t-1][:r-1]+(i,)+(0,)*(h-r)
    q=g+relative(z[d-1:t-1]+(end,),d,len(g)+1)
    return d,protected,q


class Part(NamedTuple):
    i:int
    j:int
    d:int
    protected:bool
    local:Arm
    escape:int             # first linked column in local.original, zero if none
    row:int
    global_arm:Arm|None    # None for a forest power
    result:Row             # a relatively regular table, with original E

    @property
    def power(self):
        return self.global_arm is None

    def representative(self):
        return self.result if self.power else self.global_arm.original


def final_piece(p:Row,i:int,j:int,*,check:int|None=None):
    """Only the local contraction. The moved piece need not be ordinary."""
    n=len(p)
    r=control(p[-1])
    u=p[-1][r-1]
    h=len(p[0])
    d,prot,q=section(p,i,j,check=check)
    m=len(stored(p,i))+1
    e,s=next(((k,t) for k,c in enumerate(q[m-1:-1],m)
              for t,y in enumerate(c,1) if u<=y<i),(0,0))
    if e:
        assert 2<=s<r
        local=compact(q,m,i,check=check)
    else:
        local=Arm(q,(),q)
        if check is not None:
            if i!=u:assert regular(lower(q),m,i,r)
    v=local.result
    if e and e<=len(v):
        assert e<len(v)
        before=q[:e-1]+(q[e-1][:s-1]+(i,)+(0,)*(h-s),)
        assert before>v and exact(v,before)
        w=before[m-1:]
        arm=None
    else:
        w=v[m-1:]
    assert not any(u<=t<i for c in w for t in c)
    z=p[:-1]+relative(reanchor(w,i,u),m,n)
    if e and e<len(v):
        z=z+((n,)+(0,)*(h-1),)
        arm=None
    else:arm=Arm(z,(),z)
    return Part(i,j,d,prot,local,e,s,arm,z)


def part(p:Row,i:int,j:int,*,check:int|None=None,weak=False):
    n=len(p)
    r=control(p[-1])
    u=p[-1][r-1]
    if weak:
        from marked_weakseam import compact2,regular2
        reduce_arm,is_regular=compact2,regular2
    else:
        reduce_arm,is_regular=compact,regular
    _,_,d,prot,local,e,s,arm,z=final_piece(p,i,j,check=check)
    if check is not None and i==u and not weak:
        assert regular(lower(local.original),n,u,r)
    if arm is None:
        assert ordinary(z)
        if check is not None:
            assert is_regular(z,n,u,r)
    else:
        arm=reduce_arm(z,n,u,check=check)
        z=arm.result
    return Part(i,j,d,prot,local,e,s,arm,z)


class Decision(NamedTuple):
    parts:tuple[Part,...]
    best:int
    result:Row

    @property
    def power(self):
        return control(self.result[-1])==1


def choose(p:Row,*,check:int|None=None):
    """p must be nonordinary with standard T(p). A direct return is allowed."""
    n=len(p)
    r=control(p[-1])
    u=p[-1][r-1]
    if check is not None:
        validate(p)
        assert check>=0 and standard(lower(p))
    return choose_by_cuts(p,cuts_at(p),check=check)


def choose_by_cuts(p:Row,seq:tuple[int,...],*,check=None,weak=False):
    n=len(p)
    r=control(p[-1])
    u=p[-1][r-1]
    assert len(seq)>1 and seq[0]==u
    groups=tuple(part(p,i,j,check=check,weak=weak) for i,j in zip(seq,seq[1:]+(n,)))
    unit=p[:-1]+(constant(u,r,len(p[0])),)
    best=max(range(-1,len(groups)),key=lambda t:groups[t].result if t>=0 else unit)
    h=groups[best].result if best>=0 else unit
    assert ordinary(h) and exact(unit,h)
    assert all(exact(a.result,h) for a in groups)
    decision=Decision(groups,best,h)
    if check is not None:
        from marked_linked_check import check as verify
        if weak:
            from marked_weakseam import regular2 as test
        else:test=regular
        assert test(unit,n,u,r) and test(h,n,u,r)
        assert verify(p,decision,check,turn=1,all_lower=True)
        if check:
            assert verify(p,decision,0,turn=0,all_lower=True)
    return decision


def convert(p:Row,*,quick=64,check:int|None=None,trace=False,direct=True):
    """Reduce to an ordinary parent table, still of the input height."""
    validate(p)
    if (check is not None and check<0) or quick<0:
        raise ValueError('negative budget or expansion index')
    if not p or ordinary(p):
        return p
    z=reduce_last(p,quick=quick,check=check,trace=trace)
    p=z.result
    while not ordinary(p):
        a=skip(p,len(p))
        assert a and a.level(p)=='tight'
        if direct and p[-1][0]==a.b:
            p=simple(p,a,check=check)
            if trace:print('direct',matrix_text(p))
            continue
        op=choose(p,check=check)
        if trace:
            for t,b in enumerate(op.parts):
                print('part',b.i,b.j,'row',b.row,'power' if b.power else 'return',
                      matrix_text(b.result[len(p)-1:]),'*' if t==op.best else '')
            print('ordinary',matrix_text(op.result))
        return op.result
    return p


def solve(p:Row,*,quick=64,check:int|None=None,trace=False):
    q=convert(p,quick=quick,check=check,trace=trace)
    return normalize(q,check=check is not None,k=check or 0)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    cli.add_argument('--reference',action='store_true')
    cli.add_argument('--trace',action='store_true')
    args=cli.parse_args()
    try:
        ans=solve(parse(' '.join(args.columns)),quick=0 if args.reference else 64,
                  check=args.check,trace=args.trace)
    except ValueError as err:
        cli.error(str(err))
    print(matrix_text(ans))
