"""Project a genuinely lower ordinary witness while retaining a marked column.

One step only. For the all-rows proof see marked-witness.zh-CN.md.
All positions are absolute parent addresses, starting at 1.
"""
from __future__ import annotations

from typing import NamedTuple

from parents import (Row, lower, matrix_text, parse, relative,
                     seek, standard, validate)
from ordinary_general import Move, step
from marked_gap import descent
from marked_high import Skip, skip
from marked_prefix import Front, ordinary, attach_front
from marked_spans import spans, connected, repeat_check


class Witness(NamedTuple):
    source:Row
    op:Move
    front:Front
    end:int

    @property
    def result(self):
        return self.front.result

    def verify(self,p:Row,k:int):
        x,a,s,v=self.op.x,self.op.a,self.op.s,self.op.v
        f=self.front
        y=self.source
        validate(p)
        validate(y)
        validate(f.result)
        assert y[:-1]==p[:x-1] and y[-1]<p[x-1] and y[-1][0]==p[x-1][0]
        assert seek(p[:x-1],p[x-1],y[-1])
        assert ordinary(y) and standard(y[:-1]) and not standard(y)
        assert f.result>p
        assert not self.op.separation
        # Check the unextended ordinary projection separately.
        assert self.op.check(y,k,fixed=self.op!=step(y))
        if s==1 and f.kind=='sibling':
            assert not any(a<=u<v for c in p[x:] for u in c)
            assert f.result==p[:a-1]+relative(p[v-1:],v,a)
            core=p[:a-1]+relative(p[v-1:x],v,a)
            descent(core,p[:v-1])
            return True
        if s==1 and f.kind=='sibling-low':
            assert f.t==x+1 and self.end==x
            assert f.result==p[:a-1]+relative(p[v-1:],v,a)
            descent(f.q,p[:v-1])
            return True
        t=f.t
        assert t<=(v if s==1 else self.op.b)
        assert f.q==self.op.q if s!=1 else f.q==p[:a-1]+relative(y[v-1:],v,a)
        assert f.result==f.q+relative(p[t-1:],t,len(f.q)+1)
        assert not any(a<u<t or (u==a and j>s) for c in p[t-1:]
                       for j,u in enumerate(c,1))
        assert connected(p,t,self.end)
        if x<self.end:
            assert repeat_check(p,t,x,self.end,k)
        else:
            assert s>=2 and t==self.op.b
            assert all(p[i-1][0]>=t for i in range(t+1,x+1))
            assert lower(p[:x])[-1][0]==y[-1][0]
        descent(f.q,p[:t-1])
        return True


def project(p:Row,y:Row,*,fixed=False,check:int|None=None):
    """y matches up to x-1. Lower only the terminal of p[:x] to get y.

    Return None if the premises fail or a high incoming edge would need
    a further separation. No extra terminal is created.
    """
    x=len(y)
    if x<2 or x>len(p) or p[:x-1]!=y[:-1] or p[x-1][0]!=y[-1][0]:return
    if y[-1]>=p[x-1] or not seek(y[:-1],p[x-1],y[-1]):return
    if not ordinary(y) or not standard(y[:-1]) or standard(y):return
    # Determine whether the retained part needs separation before calling
    # the fixed variant, which assumes the absence of such edges.
    op=step(y)
    a,s,v=op.a,op.s,op.v
    t,last=next((i,j) for i,j in spans(p,a) if i<=x<=j)
    if s==1 and not any(a<=u<v for c in p[x:] for u in c):
        f=attach_front(p,op)
    elif s==1 and last==x and not any(a in c[1:] for c in p[x:]):
        f=attach_front(p,op)
        assert f.kind=='sibling-low'
    else:
        if any(a in c[s:] for c in p[t-1:]):return
        if fixed:op=step(y,fixed=True)
        if op.separation:return
        if s==1:
            q=p[:a-1]+relative(y[v-1:],v,a)
            assert last>x
        else:q=op.q
        z=q+relative(p[t-1:],t,len(q)+1)
        f=Front('sibling-active' if s==1 else 'active',x,a,t,q,z)
    ans=Witness(y,op,f,last)
    if check is not None:assert ans.verify(p,check)
    return ans


def at_skip(p:Row,a:Skip|None=None,*,fixed=False,check:int|None=None):
    """Use the high suffix of the first skipped column as the witness."""
    a=a or skip(p)
    if not a:return
    x,b,r,u=a[:4]
    y=p[:x-1]+(p[x-1][:r-1]+p[b-1][r-1:],)
    return project(p,y,fixed=fixed,check=check)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    cli.add_argument('--fixed',action='store_true')
    opt=cli.parse_args()
    try:
        p=parse(' '.join(opt.columns))
        validate(p)
        w=at_skip(p,fixed=opt.fixed,check=opt.check)
    except ValueError as err:
        cli.error(str(err))
    if not w:
        print('not applicable')
        raise SystemExit(1)
    print('witness',matrix_text(w.source))
    print('x a s v',w.op.x,w.op.a,w.op.s,w.op.v,w.front.kind)
    print(matrix_text(w.result))
