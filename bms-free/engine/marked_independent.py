"""Solve a critical return with independent segments in arbitrary height.

The proof uses a relative order on a fixed interval after E=P[0]. The
comparison of two arms uses true descents and strictly shortening steps.
See marked-independent.zh-CN.md. All inputs are absolute parent pointers.
"""
from __future__ import annotations

from typing import NamedTuple

from parents import (Row, chain, control, covers, expand, lower, matrix_text,
                     parse, relative, standard, validate, compressed_path)
from ordinary_critical import Critical
from ordinary_order import ends, relative as reltree
from ordinary_total import normalize
from marked_criticalize import Reduction, reduce_last
from marked_high import skip
from marked_loops import Combination, attach, verify_lower
from marked_prefix import ordinary
from marked_return import exact, simple
from marked_round import Round, split, verify_upper
from marked_spans import fence


def bounded(z:Row,n:int,u:int,r:int=2) -> bool:
    """E=z[:n-1]. All new columns use internal parents or addresses <=u."""
    return (0<u<n and n-1<=len(z)<=2*n-u-1 and ordinary(z)
            and all(c[0]>=u and all(not (u<v<n or v==u and j>r)
                                    for j,v in enumerate(c,1))
                    for c in z[n-1:]))


def regular(z:Row,n:int,u:int,r:int=2) -> bool:
    """Check precisely the ancestor comparisons that are visible after E."""
    if not bounded(z,n,u,r):
        return False
    # Check all relevant pairs. A comparison with u that is ignored at
    # a high row must not mask a comparison with an earlier ancestor.
    last=ends(z)
    data={}
    def desc(i):
        if i not in data:
            data[i]=reltree(z,i,last[i])
        return data[i]
    if not standard(z[:n-1]):
        return False
    for b,y in enumerate(z[n-1:],n):
        for k,t in enumerate(y):
            for a in (range(1,b) if k==0 else chain(z,b,k-1)):
                if z[a-1][k]!=t:
                    continue
                if a<n and (not k or a>u or a==u and k>=r):
                    continue
                l,right=z[a-1][k+1:],y[k+1:]
                if l<right or l==right and desc(a)<desc(b):
                    return False
    return True


def source(z:Row,n:int,u:int,r:int=2):
    """Raise the first occurrence of the high suffix on a chain to u."""
    for i in range(n,len(z)+1):
        if z[i-1][r-1:]==z[u-1][r-1:] and u in chain(z,i,r-2):
            return z[:i-1]+(z[i-1][:r-1]+(u,)+(0,)*(len(z[0])-r),)
    raise ValueError("no eligible position")


class Contraction(NamedTuple):
    gate:Row
    a:int
    s:int
    d:int
    result:Row

    def verify(self,p:Row,n:int,u:int,k:int=1):
        x=len(p)
        r=control(p[-1])
        g,a,s,d,q=self
        w=len(g)-a
        t=x-a-d*w
        v=a+d*w
        assert s==control(g[-1]) and a==g[-1][s-1]>=n
        assert 0<=t<w and d>0 and v<=x
        assert regular(g,n,u,r) and bounded(q,n,u,r)
        assert lower(p)==expand(g,d+1,limit=x)
        assert lower(q)==lower(p)[:len(q)]
        assert q>g>p and exact(g,q,check=True)
        if s==1:
            assert p[:a-1]==q[:a-1]
            assert p==p[:v-1]+relative(q[a-1:],a,v)
            assert g[-1][0]==a and p[v-1][0]==p[a-1][0]
            assert exact(p[:len(g)-1],q,check=True)
        elif not t:
            assert s<r and q[-1][r-1]==p[-1][r-1]==u<a
            assert covers(q,p,(*range(1,a),x))
            assert Critical(g,s,a,w,d,t,'head',q)._head(p,k)
        else:
            assert q[-1][r-1]==p[-1][r-1]==u<a
            assert covers(q,p,(*range(1,a),*range(v,x+1)))
            assert Critical(g,s,a,w,d,t,'body',q)._body(p,k)
        return True


class Arm(NamedTuple):
    original:Row
    steps:tuple[Contraction,...]
    result:Row


def compact(p:Row,n:int,u:int,*,check:int|None=None):
    """Make an arm regular by using the standard-relative source of T(p)."""
    r=control(p[-1])
    z=lower(p)
    top=source(z,n,u,r)
    if check is not None:
        assert bounded(p,n,u,r) and regular(z,n,u,r) and regular(top,n,u,r)
        assert r>=2 and p[-1][r-1]==u
        assert u in chain(p,len(p),r-2)
    # A single path suffices. On further contractions only the prefix of
    # this path through the new endpoint is relevant.
    steps=compressed_path(z,top)
    assert steps is not None and steps
    q=p
    path=[]
    j=len(steps)-1
    while True:
        x=len(q)
        while j>=0 and steps[j].width>x:
            j-=1
        assert j>=0
        move=steps[j]
        b=move.width
        g=q[:b-1]+(move.final,)
        if g==q:
            break
        s=control(g[-1])
        a=g[-1][s-1]
        w=b-a
        d,t=divmod(x-a,w)
        assert a>=n and d>0 and (t or s<r)
        if s==1:
            out=q[:a-1]+relative(q[a+d*w-1:],a+d*w,a)
        elif t:
            out=q[:a+t-1]+relative(q[-1:],a+d*w,a)
        else:
            out=q[:a-1]+(q[a-1][:r-1]+q[-1][r-1:],)
        op=Contraction(g,a,s,d,out)
        assert len(out)<len(q) and out>g>q
        if check is not None:
            op.verify(q,n,u,check)
        path.append(op)
        q=out
    if check is not None:
        assert regular(q,n,u,r) and exact(q,top,check=True)
    return Arm(p,tuple(path),q)


class Selection(NamedTuple):
    cycle:Round
    arms:tuple[Arm|None,...]

    @property
    def result(self):
        return self.cycle.result

    def verify(self,p:Row,k:int=1):
        op=self.cycle
        n=len(p)
        r=control(p[-1])
        u=p[-1][r-1]
        best=op.parts[op.best]
        winner=self.arms[op.best]
        whole=best._replace(start=u,passive=p[:-1])
        assert verify_lower(p,Combination(u,r,(whole,best),0,1,(),op.result),k)
        assert ordinary(op.result) and op.result==winner.original
        for item,arm in zip(op.parts,self.arms):
            if item.protected:
                sep=fence(item.raw,u,r+1)
                assert sep and sep.result==item.packed
                sep.verify(item.raw,k)
            if arm:
                assert arm.original==attach(p[:-1],item.packed,u)
                assert exact(arm.result,winner.result,check=True)
            verify_upper(p,op,item,k)
        return True


def select(p:Row,*,check:int|None=None):
    """Given a critical indirect independent return, choose an ordinary table."""
    r=control(p[-1])
    u=p[-1][r-1]
    n=len(p)
    groups=split(p)
    if not groups or not any(len(g.packed)>u+1 for g in groups):
        return
    arms=tuple(compact(attach(p[:-1],g.packed,u),n,u,check=check)
               if len(g.packed)>u+1 else None for g in groups)
    best=max((i for i,v in enumerate(arms) if v),key=lambda i:arms[i].result)
    win=arms[best]
    # Return the original winning arm, whose rank equals the compact one's.
    assert all(exact(z.result,win.result) for z in arms if z)
    op=Selection(Round(groups,best,0,win.original),arms)
    if check is not None:
        op.verify(p,check)
    return op

class Conversion(NamedTuple):
    reduction:Reduction
    direct:int
    selection:Selection|None
    ordinary:Row

    @property
    def kind(self):
        return 'select' if self.selection else 'direct' if self.direct else 'ordinary'


def to_ordinary(p:Row,*,quick=64,check:int|None=None,trace=False):
    """Equirank conversion. No search depth or width parameter is needed."""
    if not p or (r:=control(p[-1]))<2:
        raise ValueError('last control must be at least 2')
    z=reduce_last(p,quick=quick,check=check,trace=trace)
    p=z.result
    num=0
    while not ordinary(p):
        a=skip(p,len(p))
        assert a and a.r==r and a.level(p)=='tight'
        if p[-1][0]==a.b:
            p=simple(p,a,check=check)
            num+=1
            if trace:print('direct',matrix_text(p))
            continue
        op=select(p,check=check)
        if op is None:
            return None
        if trace:
            for i,v in enumerate(op.arms):
                if v:print('arm',i,matrix_text(v.original),'->',matrix_text(v.result))
            print('winner',op.cycle.best)
        assert ordinary(op.result)
        return Conversion(z,num,op,op.result)
    return Conversion(z,num,None,p)


def solve(p:Row,*,quick=64,check:int|None=None,trace=False):
    op=to_ordinary(p,quick=quick,check=check,trace=trace)
    if op is None:return None
    if trace:print('ordinary',matrix_text(op.ordinary))
    return normalize(op.ordinary,check=check is not None,k=check or 0)


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--reference',action='store_true')
    cli.add_argument('--check',type=int)
    cli.add_argument('--trace',action='store_true')
    args=cli.parse_args()
    ans=solve(parse(' '.join(args.columns)),quick=0 if args.reference else 64,
              check=args.check,trace=args.trace)
    print(matrix_text(ans) if ans is not None else 'dependent segments')
