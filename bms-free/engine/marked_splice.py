"""Tight marked returns with references after the return.

Prove the upper comparison using a periodic frame. Obtain a lower comparison
by projection or by moving the terminal column. See marked-splice.zh-CN.md.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import (Row, chain, control, relative, validate, covers,
                     lower, parse, matrix_text)
from marked_block import Block, Restore, duplicate, find_restore, sealed, rooted
from marked_frame import Frame, find_frame
from marked_high import Skip, skip
from marked_prefix import Front, prefix_step
from marked_return import Projection, images, verify_projection, first_child
from marked_spans import repeat, spans, connected, fence


def window(p:Row,b:int,x:int):
    """No prefix standardness needed for a closed return at specified b,x."""
    if not 1<b<x<=len(p):
        return
    r=control(p[x-1])
    if r<2:
        return
    u=p[x-1][r-1]
    if (not u<b or b not in chain(p,x,r-2) or u not in chain(p,b,r-2)
            or p[b-1][r-1:]!=p[u-1][r-1:] or not sealed(p,b,x,r)):
        return
    t,e=next((i,j) for i,j in spans(p,b) if i<=x<=j)
    if e!=x:
        return
    m=p[b-1][:r-1]+(u,)+p[x-1][r:]
    prot=any(b in c[r:] for c in p[t-1:x])
    return Skip(x,b,r,u,m,p[b-1],t,e,prot,False)


def windows(p:Row):
    for x in range(len(p),2,-1):
        r=control(p[x-1])
        if r<2:
            continue
        u=p[x-1][r-1]
        for b in chain(p,x,r-2):
            if b<=u:
                break
            if hit:=window(p,b,x):
                yield hit


def tight(p:Row,a:Skip|None,check:int|None):
    if a is None or check is not None:
        validate(p)
        if not p:
            return
        if a is None:
            a=skip(p)
    if a and a.level(p)=='tight':
        if a!=window(p,a.b,a.x):
            raise ValueError('wrong boundary for a closed return')
        return a


class Lift(NamedTuple):
    upper:Frame
    result:Row

    @property
    def kind(self):
        return 'lift'


def lift(p:Row,a:Skip|None=None,*,nodes=3000,check:int|None=None):
    """Replace [b,x] by one column. Allow incoming edges through row r."""
    a=tight(p,a,check)
    if not a:
        return
    x,b,r,u=a.x,a.b,a.r,a.u
    short=p[:b-1]+(a.high,)
    hit=find_frame(p[:x],short,b,nodes=nodes,stable=True)
    if not hit:
        return
    result=short+relative(p[x:],x+1,b+1)
    if check is not None:
        validate(result)
        assert hit.stable(p)
        assert sealed(p,b,x,r)
        assert covers(short,p[:x],(*range(1,b),x))
        hit.verify(p[:x],short,check)
    return Lift(hit,result)


class Prepare(NamedTuple):
    start:int
    end:int
    clone:Block|None
    result:Row


def prepare(p:Row,a:Skip,v:int,*,start=None,check:int|None=None):
    """Move references off (v,x], then separate references to v above row 1."""
    x,b=a.x,a.b
    t=l=0
    z=p
    if not sealed(z,v,x):
        t=start if start is not None else b
        if t<=v or t>x:
            return
        i,l=next((i,j) for i,j in spans(p,t-1) if i<=x<=j)
        if i!=t or l<=x or not connected(p,t,l):
            return
        z=repeat(p,t,x,l)
        if not sealed(z,v,x):
            return
    dup=duplicate(z,v,x)
    if dup:
        if check is not None:
            dup.verify(z,check)
        z=dup.result
    assert sealed(z,v,x,1)
    return Prepare(t,l,dup,z)


class Splice(NamedTuple):
    before:Prepare
    lower:Projection
    upper:Frame
    recovered:Restore|None
    after:tuple[Front,...]
    result:Row

    @property
    def kind(self):
        return ('splice'+('-repeat' if self.before.start else '')+
                ('-copy' if self.before.clone else '')+
                ('-restore' if self.recovered else '')+
                ('-prefix' if self.after else ''))


def projections_at(p:Row,a:Skip,*,check:int|None=None,common_first=True):
    """The insertion proof works uniformly even when the old K is empty."""
    x,b,r,u,_,_,t,_,prot,_=a
    if t>=x:
        return
    z=p[:x]
    if prot:
        op=fence(z,b,r+1)
        if not op or op.l!=x:
            return
        if check is not None:
            op.verify(z,check)
        z=op.result
        t=b+1
    if not rooted(z,t,len(z)):
        return
    if not sealed(z,b,t-1,r):
        return
    full=tuple(range(t,len(z)))
    path=tuple(reversed(tuple(i for i in chain(z,len(z),0) if i>=t)))
    for v in range(b,u,-1):
        if common_first and p[v-1][0]!=u:
            continue
        for ids in dict.fromkeys((full,path)):
            q=images(z,a,t,v,ids)
            if common_first and q[v-1][0]!=u:
                continue
            try:
                validate(q)
            except ValueError:
                continue
            op=Projection('project-fence' if prot else 'project',t,v,ids,q)
            if check is not None:
                assert not any(b<y<t or y==b and j>r for c in z[t-1:]
                               for j,y in enumerate(c,1))
                assert covers(p[:b],lower(z),(*range(1,b),len(z)))
                verify_projection(z,a,op,check)
            yield op


def splices(p:Row,a:Skip|None=None,*,nodes=3000,cleanup=6,check:int|None=None):
    """Yield strictly increasing equirank steps. Failure is inconclusive."""
    a=tight(p,a,check)
    if not a:
        return
    x,b=a.x,a.b
    for op in projections_at(p,a,check=check):
        v,q=op.prefix,op.result
        prep=prepare(p,a,v,check=check)
        if not prep and v<b and v in chain(p,b,0):
            prep=prepare(p,a,v,start=first_child(p,b,v),check=check)
        if not prep:
            continue
        fr=find_frame(p[:x],q,v,nodes=nodes)
        if not fr:
            continue
        z=q+relative(prep.result[x:],x+1,len(q)+1)
        if check is not None:
            fr.verify(p[:x],q,check)
            validate(z)
        rec=None
        if prep.clone or prep.start:
            nb=len(q)+1+(b-v if prep.clone else b-prep.start)
            rec=find_restore(z,nb,nb+x-b,trials=80)
            if rec:
                if check is not None:
                    rec.verify(z,check)
                z=rec.result
        path=[]
        for i in range(cleanup+1):
            if z>p:
                yield Splice(prep,op,fr,rec,tuple(path),z)
                break
            if i==cleanup:
                break
            step=prefix_step(z,check=check)
            if not step:
                break
            path.append(step)
            z=step.result


def splice(p:Row,a:Skip|None=None,**kwargs):
    return next(splices(p,a,**kwargs),None)


def insert_high(p:Row,a:Skip|None=None,*,check:int|None=None):
    """If W uses b, insert M before b by repetition followed by coverage."""
    a=tight(p,a,check)
    if not a or not any(a.b in c for c in p[a.x:]):
        return
    b,x=a.b,a.x
    if not connected(p,b,x):
        return
    out=p[:b-1]+(a.high,)+relative(p[b-1:],b,b+1)
    if check is not None:
        t,l=next((i,j) for i,j in spans(p,b-1) if i<=x<=j)
        assert t==b and l>x
        big=repeat(p,b,x,l)
        assert covers(out,big,(*range(1,b),*range(x,len(big)+1)))
        assert covers(p,out,(*range(1,b),*range(b+1,len(out)+1)))
    return out


def insert_seam(p:Row,a:Skip|None=None,*,check:int|None=None):
    """Factor the last non-nearest edge. The caller decides how to continue."""
    a=tight(p,a,check)
    if not a:
        return
    x,r=a.x,a.r
    z=lower(p[:x])+((x,)*(r-1)+p[x-1][r-1:],)+relative(p[x:],x+1,x+2)
    if check is not None:
        validate(z)
        op=find_restore(z,x,x+1)
        assert op and op.result==p
        op.verify(z,check)
    return z


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int,default=2)
    args=cli.parse_args()
    p=parse(' '.join(args.columns))
    hit=lift(p,check=args.check) or splice(p,check=args.check)
    if hit:
        print(hit.kind,matrix_text(hit.result))
        print('periods',hit.upper.periods,'images',hit.upper.where)
    else:
        print('no splice certificate')
