"""Extend an ordinary-prefix rewrite to arbitrary legally marked suffixes.

Spans, not preorder endpoints, determine the kept material.  See
marked-prefix.zh-CN.md. The next obstruction, if any, has a non-nearest
edge at row 2 or higher. This is only a part of a normalizer.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row, relative, natural, depths, validate, matrix_text, parse,
                     standard, covers, control)
from marked_gap import crossing, descent
from marked_spans import fence, spans, connected
from ordinary_general import locate, step


class Front(NamedTuple):
    kind: str
    x: int
    a: int
    t: int
    q: Row
    result: Row


def ordinary(p: Row):
    return natural(depths(p)) == p


def ordinary_front(p: Row, x: int, *, check: int | None = None):
    """p[:x] is ordinary, p[:x-1] is standard, p[:x] is not standard."""
    op = step(p[:x])
    assert op and op.x == x
    if check is not None:
        assert ordinary(p[:x]) and op.check(p[:x],check)
    return attach_front(p,op,check=check)


def attach_front(p: Row, op, *, check: int | None = None):
    """The same context rule for a separately certified projection."""
    x,a,s,v = op.x,op.a,op.s,op.v
    if s == 1:
        q = p[:a-1]+relative(p[v-1:x],v,a)
        if not any(a<=y<v for c in p[x:] for y in c):
            return Front('sibling',x,a,v,q,p[:a-1]+relative(p[v-1:],v,a))
    else:
        q = op.q

    t,l = next((i,j) for i,j in spans(p,a) if i<=x<=j)
    assert t <= (v if s==1 else op.b)
    active = l>x or op.active
    first = t if active else x+1
    if any(a in c[s:] for c in p[first-1:]):
        sep = fence(p,a,s+1)
        assert sep
        if check is not None:
            sep.verify(p,check)
            if s==1:
                assert sep.l>x
                assert connected(sep.result,a+1,sep.l+1)
                descent(q,p[:a])
        z=q+relative(sep.result[a:],a+1,len(q)+1)
        return Front('sibling-fence' if s==1 else 'fence',x,a,a+1,q,z)
    if check is not None:
        assert not any(a<y<first for c in p[first-1:] for y in c)
        if s==1:
            assert t<=v and (active or t==v)
            descent(q,p[:t-1])
            if active:
                assert connected(p,t,l) and x<l
    z=q+relative(p[first-1:],first,len(q)+1)
    kind = ('sibling-active' if active else 'sibling-low') if s==1 else (
            'active' if active else 'closed')
    return Front(kind,x,a,first,q,z)


def prefix_step(p: Row, *, check: int | None = None):
    hit = locate(p)
    if not hit:
        return
    x=hit[0]
    if ordinary(p[:x]):
        op = ordinary_front(p,x,check=check)
    else:
        gap=crossing(p,x)
        if not gap:
            return
        if check is not None:
            gap.verify(p,check)
        op=Front('gap-'+gap.kind,x,gap.j,gap.t,(),gap.result)
    assert op.result > p
    if check is not None:
        validate(op.result)
    return op


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('columns',nargs='+')
    parser.add_argument('--limit',type=int,default=50)
    args=parser.parse_args()
    p=parse(' '.join(args.columns))
    validate(p)
    for _ in range(args.limit):
        op=prefix_step(p,check=1)
        if op is None:
            print('standard' if standard(p) else 'higher crossing',matrix_text(p))
            break
        p=op.result
        print(op.kind,matrix_text(p))
    else:
        print('step limit')
