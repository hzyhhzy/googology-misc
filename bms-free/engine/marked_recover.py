"""Repeated upper comparison using an internal cut recovered by real descent.

See marked-recover.zh-CN.md. The finite calculation never assumes that rank
is ordered lexicographically outside the standard domain.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import combinations, islice
from typing import NamedTuple

from parents import (Row, chain, covers, expand, matrix_text, parse,
                     relative, validate)
from marked_block import can_raise,sealed
from marked_return import Match, exact, walk
from marked_spans import repeat


def comparison(smaller:Row,larger:Row,start:int,*,steps=12,check=None):
    """Uniform before start, including insertions after the old prefix."""
    if smaller[:start-1]!=larger[:start-1]:
        return
    if exact(smaller,larger,check=check is not None):
        return Match('descent',(),())
    if steps<=0:
        return
    width=max(len(smaller),len(larger))+36
    rhs=list(walk(larger,start,1,steps=steps,width=width,check=check))
    for q,path in walk(smaller,start,1,steps=steps,width=width,check=check):
        for z,op in reversed(rhs):
            if exact(q,z,check=check is not None):
                return Match('local',path,op)


@lru_cache(4096)
def possible(smaller:Row,larger:Row,start:int,steps=8):
    """Only cache yes/no answers, never a full sequence of large tables."""
    return comparison(smaller,larger,start,steps=steps) is not None


class Recovery(NamedTuple):
    b:int
    x:int
    d:int               # a first-row ancestor of b strictly above u
    keep:int            # last position mapped into the unchanged part
    where:tuple[int,...]
    goal:Row             # recovered prefix ending at a cut at the seam
    match:Match
    result:Row
    periods:int=1
    replaced:int=0        # original first column after the enlarged prefix

    @property
    def kind(self):
        return ('recover-'+('prefix-' if self.replaced else '')+
                ('long-' if self.periods>1 else '')+self.match.tag)

    def verify(self,p:Row,k=1):
        b,x,d,j,im,g,match,result,periods,t=self
        assert k>=0 and periods>=1
        r,u,q=can_raise(p,b,x)
        w=b-u
        assert d>u and d in chain(p,b,0)
        a=expand(q,periods)
        h=b+d-u
        if t:
            assert b<t<=x and a[:b]==p[:b] and sealed(p,b,t-1)
            assert comparison(p[:t-1],a[:h-1],b+1,steps=8,check=k)
            assert result==q+relative(p[x:],x+1,b+1)
            assert covers(q,p[:x],(*range(1,b),x))
            z=a[:h-1]+relative(p[t-1:],t,h)
            validate(z)
            return self._replace(x=x+h-t,replaced=0).verify(z,k)
        pos=(*range(b+1),*im)
        assert b<=j<x and len(pos)==j+1 and pos[-1]<h
        assert covers(p[:j],a,pos[1:])
        assert g==make_goal(p,b,x,r,a,h,pos)
        validate(g)
        validate(result)
        assert covers(q,p[:x],(*range(1,b),x))
        assert result==q+relative(p[x:],x+1,b+1)
        assert comparison(g,a,h,steps=max(len(match.left),len(match.right)),
                          check=k)
        # At each stage cur is a copy of u. Material saved before h is
        # copied whole when taking the edge recovered at the end of g.
        big=expand(q,2*k+periods)
        cur=u
        chosen=list(range(1,u))
        for i in range(k+1):
            off=cur-u
            v=b+off
            start=h+off
            chosen.extend(range(cur,v))
            chosen.extend(t+off for t in pos[b:])
            if i<k:
                last=cur+(2*(k-i)+periods)*w-1
                big=repeat(big,start,last,last+1)
                extra=last-start+1
            else:
                extra=0
            f=(*range(u),*range(cur,start))
            assert covers(a[:h-1],big,f[1:])
            def move(c):
                return tuple(f[y] if y<h else y+off+extra for y in c)
            held=start+extra-1
            assert big[held:held+len(a)-h+1]==tuple(map(move,a[h-1:]))
            big=big[:held]+tuple(map(move,g[h-1:]))
            validate(big)
            assert big[-1][r-1]==v
            chosen.extend(range(held+1,len(big)))
            if i<k:
                cur=len(big)
                big=expand(big,1,limit=cur+(2*(k-i)+periods-1)*w-1)
        assert covers(expand(p[:x],k),big,chosen)
        return True


def make_goal(p:Row,b:int,x:int,r:int,a:Row,h:int,pos:tuple[int,...]):
    """Send the final control to b. Keep and relabel the selected earlier points."""
    j=len(pos)-1
    suffix=p[j:x-1]+(p[x-1][:r-1]+(b,)+p[x-1][r:],)
    return a[:h-1]+tuple(tuple(pos[y] if y<=j else y+h-j-1 for y in c)
                         for c in suffix)


def recover(p:Row,b:int,x:int,*,steps=12,trials=48,periods=3,
            check:int|None=None):
    """Upper comparison of a marked return by restoring a higher cut."""
    args=can_raise(p,b,x)
    if not args:
        return
    r,u,q=args
    d=next((i for i in chain(p,b,0) if i>u and p[i-1][0]<=u),None)
    if not d:
        return
    a=expand(q,1)
    if not covers(p[:b],a,range(1,b+1)):
        return
    h=b+d-u
    for j in range(b,min(h,x)):
        for im in islice(combinations(range(b+1,h),j-b),trials):
            trials-=1
            pos=(*range(b+1),*im)
            if not covers(p[:j],a,pos[1:]):
                continue
            goal=make_goal(p,b,x,r,a,h,pos)
            try:
                validate(goal)
            except ValueError:
                continue
            for m in range(1,periods+1):
                source=a if m==1 else expand(q,m)
                match=comparison(goal,source,h,steps=steps,check=check)
                if not match:
                    continue
                result=q+relative(p[x:],x+1,b+1)
                hit=Recovery(b,x,d,j,im,goal,match,result,m)
                if check is not None:
                    hit.verify(p,check)
                return hit
        if trials<=0:
            break
    if a[:b]==p[:b]:
        # The later active segment never mentions (b,t). Enlarge just
        # this interval by moving the comparison above the fixed B.
        prefix=a[:h-1]
        for t in (x,*chain(p,x,0)):
            if t<=b+1:
                break
            if not sealed(p,b,t-1) or prefix==p[:t-1]:
                continue
            if not possible(p[:t-1],prefix,b+1):
                continue
            z=prefix+relative(p[t-1:],t,h)
            # The identity embedding up to h-1 has no search cost.
            if not can_raise(z,b,x+h-t):
                continue
            goal=make_goal(z,b,x+h-t,r,a,h,tuple(range(h)))
            try:
                validate(goal)
            except ValueError:
                continue
            for m in range(1,periods+1):
                match=comparison(goal,expand(q,m),h,steps=steps)
                if not match:
                    continue
                out=q+relative(p[x:],x+1,b+1)
                hit=Recovery(b,x,d,h-1,tuple(range(b+1,h)),goal,match,out,m,t)
                if check is not None:
                    hit.verify(p,check)
                return hit


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('b',type=int)
    cli.add_argument('x',type=int)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int,default=2)
    args=cli.parse_args()
    p=parse(' '.join(args.columns))
    validate(p)
    op=recover(p,args.b,args.x,check=args.check)
    if op:
        print(op.kind,matrix_text(op.result))
        print('periods',op.periods,'goal',matrix_text(op.goal))
    else:
        print('no recovery certificate')
