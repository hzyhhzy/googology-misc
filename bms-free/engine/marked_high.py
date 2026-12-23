"""Raise a skipped high parent by a later witness or its first seam.

Indices start at one. This code handles the non-closed cases in
marked-high.zh-CN.md. A tight return is explicitly left to the caller.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row, Column, chain, control, relative, validate, covers,
                     parse, matrix_text, standard, lower, expand)
from marked_spans import fence, spans, connected, repeat
from marked_gap import descent
from ordinary_general import locate


class Skip(NamedTuple):
    x: int
    b: int
    r: int
    u: int
    high: Column
    seam: Column
    t: int
    end: int
    protected: bool
    later: bool

    def level(self,p: Row):
        if self.end>self.x or control(p[self.x-1])>self.r or self.later:
            return 'high'
        return 'seam' if self.seam>p[self.b-1] else 'tight'


def skip(p: Row,x: int | None = None) -> Skip | None:
    """The first non-nearest row after a standard prefix, ignoring row 1 gaps."""
    if x is None:
        hit=locate(p)
        if not hit:
            return
        x=hit[0]
    col=p[x-1]
    if col[0] and col[0]!=x-1 and col[0] not in chain(p,x-1,0):
        return
    for r in range(2,control(col)+1):
        u=col[r-1]
        b=next((i for i in chain(p,x,r-2) if i>u and p[i-1][r-1]<u),None)
        if not b:
            continue
        m=p[b-1][:r-1]+(u,)+(0,)*(len(col)-r)
        l=p[b-1][:r-1]+p[u-1][r-1:]
        assert l>=p[b-1]
        t,e=next((i,j) for i,j in spans(p,b) if i<=x<=j)
        protected=any(b in c[r:] for c in p[t-1:])
        later=any(b in c[r:] for c in p[x:])
        return Skip(x,b,r,u,m,l,t,e,protected,later)


class Raised(NamedTuple):
    info: Skip
    kind: str
    start: int
    result: Row


def raise_skip(p: Row,a: Skip | None = None,*,check: int | None = None):
    a=a or skip(p)
    if not a or a.level(p)=='tight':
        return
    x,b,r,u,m,l,t,e,protected,later=a
    level=a.level(p)
    chosen=m if level=='high' else l
    q=p[:b-1]+(chosen,)
    z=p
    last=x
    end=e
    if protected:
        sep=fence(p,b,r+1)
        assert sep
        if check is not None:
            sep.verify(p,check)
        z=sep.result
        t=b+1
        last=x+1
        end=next(j for i,j in spans(z,b) if i<=last<=j)
    out=q+relative(z[t-1:],t,b+1)
    assert out>p
    if check is not None:
        validate(out)
        assert standard(p[:x-1])
        assert not any(b<y<t or (y==b and j>r)
                       for c in z[t-1:] for j,y in enumerate(c,1))
        descent(q,z[:t-1])
        assert connected(z,t,end)
        if end>last:
            tmp=repeat(z,t,last,end)
            assert tmp[:last]==z[:last]
        else:
            assert control(z[last-1])>=2
            test=lower(z[:last])
            assert test[-1][0]==z[last-1][0]
            assert len(test)==last and (level=='seam' or control(z[last-1])>r)
        witness=z[:last] if end>last else lower(z[:last])
        assert covers(q,witness,(*range(1,b),last))
    return Raised(a,level+('-fence' if protected else ''),t,out)


if __name__ == "__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("columns",nargs="+")
    args=cli.parse_args()
    p=parse(" ".join(args.columns))
    validate(p)
    info=skip(p)
    print(info)
    op=raise_skip(p,info,check=1)
    if op:
        print(op.kind,matrix_text(op.result))
