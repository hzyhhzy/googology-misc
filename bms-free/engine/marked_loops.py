"""Maxima of independent return segments in arbitrary finite height.

See marked-loops.zh-CN.md. The order tests use *actual descents*. No
assumption of agreement between lex order and rank on marked tables.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import (Row, chain, control, covers, expand, matrix_text,
                     parse, relative, validate)
from marked_block import rooted, sealed
from marked_return import exact, first_child, plug
from marked_spans import fence, repeat


class Segment(NamedTuple):
    start:int
    stop:int
    raw:Row
    passive:Row       # through the child trees before the active child
    active:Row        # use the full raw return if shielding is needed
    packed:Row        # active, shielded when necessary

    @property
    def protected(self):
        return self.packed!=self.active


def attach(k:Row,a:Row,u:int):
    """A common prefix through u, then the passive and the active tail."""
    assert k[:u]==a[:u]
    return k+relative(a[u:],u+1,len(k)+1)


def segment(p:Row,u:int,r:int,i:int,j:int):
    """Treat [i,j) and the low rows at j as a separate loop at u."""
    low=p[j-1][:r-1]
    if (p[i-1][r-1:]!=p[u-1][r-1:] or min(low)<i
            or any(u<=v<i for col in p[i:j-1] for v in col)
            or not rooted(p,i,j-1)):
        return
    last=tuple(v+u-i for v in low)+(u,)+(0,)*(len(p[0])-r)
    raw=p[:u]+relative(p[i:j-1],i,u)+(last,)
    try:
        validate(raw)
    except ValueError:
        return
    n=len(raw)
    d=first_child(raw,n,u)
    if not rooted(raw,d,n):
        return
    k=raw[:d-1]
    if any(u in col[r:] for col in raw[d-1:]):
        sep=fence(raw,u,r+1)
        if not sep or sep.l!=n or sep.exception!=r:
            return
        a=raw
        packed=sep.result
    else:
        a=p[:u]+relative(raw[d-1:],d,u+1)
        packed=a
    return Segment(i,j,raw,k,a,packed)


def first_index(large:Row,small:Row,u:int,check:bool=False):
    """Index j so large[j] really descends to small, or None."""
    if large<=small:
        return
    w=len(large)-u
    j=max(1,(len(small)-u+w-1)//w)
    if exact(small,expand(large,j),check=check):
        return j


class Combination(NamedTuple):
    u:int
    r:int
    segments:tuple[Segment,...]
    passive:int
    active:int
    indices:tuple[int,...]
    result:Row

    @property
    def kind(self):
        return 'combine-fence' if self.segments[self.active].protected else 'combine'

    def verify(self,p:Row,k:int=1):
        u,r,parts,left,right,indices,q=self
        assert k>=0
        assert self==combine(p,[a.start for a in parts],verify_paths=True)
        validate(q)
        for part in parts:
            if part.protected:
                fence(part.raw,u,r+1).verify(part.raw,k)
        verify_lower(p,self,k)
        for part,j in zip(parts,indices):
            verify_upper(self,part,j,k)
        return True


def combine(p:Row,cuts,*,verify_paths=False):
    """Input through the last edge, cuts = [u, ..., b], no final x."""
    if not p:
        return
    cuts=tuple(cuts)
    x=len(p)
    r=control(p[-1])
    if (r<2 or len(cuts)<2 or not 1<=cuts[0] or cuts[-1]>=x
            or tuple(sorted(set(cuts)))!=cuts):
        return
    u=p[-1][r-1]
    if u!=cuts[0]:
        return
    parts=[]
    for i,j in zip(cuts,cuts[1:]+(x,)):
        part=segment(p,u,r,i,j)
        if not part:
            return
        parts.append(part)
    left=max(range(len(parts)),key=lambda i:parts[i].passive)
    right=max(range(len(parts)),key=lambda i:(len(parts[i].active)>u+1,parts[i].active))
    best=parts[right]
    k=parts[left].passive
    indices=[]
    for a in parts:
        if not exact(a.passive,k,check=verify_paths):
            return
        j=0
        if a.active!=best.active and len(a.active)>u+1:
            j=first_index(best.active,a.active,u,verify_paths)
            if j is None:
                return
        indices.append(j)
    q=attach(k,best.packed,u)
    return Combination(u,r,tuple(parts),left,right,tuple(indices),q)


def room(z:Row,b:int,t:int,f:int,end:int,word:Row,r:int):
    """Repeat [t, through word at f] and replace the first piece by b + word.

    word uses b, the fixed earlier background and internal addresses.
    """
    last=f+len(word)
    big=repeat(z,t,last,end)
    small=z[:b]+word
    assert covers(small,big[:last],(*range(1,b),*range(f,last+1)))
    assert all(b in chain(big,f,s) for s in range(r-1))
    assert sealed(big,b,last,r)
    q=small+relative(big[last:],last+1,len(small)+1)
    validate(q)
    return q


def verify_lower(p:Row,op:Combination,k:int):
    """Build k+1 selected segments, each supplied with a maximal passive part."""
    u,r,parts,lp,ap,_,q=op
    left,best=parts[lp],parts[ap]
    w=len(p)-u
    word=left.passive[u:]
    stride=len(q)-u
    if len(best.active)==u+1:
        z=expand(p,k)
        pos=(*range(1,u),*(left.start+i*w+t for i in range(k+1)
                           for t in range(stride)))
        assert covers(expand(q,k),z,pos)
        return
    z=expand(p,2*k+2)
    positions=[]
    for i in reversed(range(k+1)):
        before=len(z)
        b=best.start+2*i*w
        # A spare, unmodified occurrence of the passive winner.
        f=left.start+(2*i+1)*w
        end=b+2*w
        if best.protected:
            g=fence(z,b,r+1)
            assert g and not g.exception
            z=g.result
            t=b+1
            f+=1
            end+=1
        else:
            t=b+1+len(best.passive)-u
        if word:
            z=room(z,b,t,f,end,relative(word,u,b),r)
        else:
            assert t==b+1
        positions=list(range(b,b+stride))+[j+len(z)-before for j in positions]
    assert covers(expand(q,k),z,(*range(1,u),*positions))
    return True

def verify_upper(op:Combination,part:Segment,j:int,k:int):
    """Witness F_part(H[k]) <= H[l]. j>0 uses a replayed slot in H[l]."""
    u,r,parts,lp,ap,_,h=op
    left,best=parts[lp],parts[ap]
    w=len(h)-u
    d=len(left.passive)+1
    small=part.active
    if len(small)==u+1:
        z=expand(h,k+1)
        target=plug(attach(left.passive,small,u),expand(h,k),u,r)
        assert covers(target,z,(*range(1,d),*range(u+w,len(z)+1)))
        return True
    old=k+int(not part.protected and d>u+1)
    prior=expand(h,old)
    goal=plug(small,prior,u,r)
    off=int(best.protected)
    if j==0:
        assert small==best.active
        z=expand(h,old+1)
        im=(*range(1,u),d if off else u,*range(d+off,len(z)+1))
        assert covers(goal,z,im)
    else:
        assert first_index(best.active,small,u,True)==j
        z=expand(h,max(j,old+1))
        end=len(prior)
        big=repeat(z,d,end,u+(old+1)*w)
        delta=end-d+1
        pos=list(range(1,u))
        n=len(best.active)-u
        for i in range(j+1):
            head=d+delta+i*w if off else u+(delta if i else 0)+i*w
            pos.append(head)
            tail=d+delta+i*w+off
            pos.extend(range(tail,tail+n-1))
        assert covers(expand(best.active,j),big,pos)
        v=pos[u-1]
        fixed=max(end,v)
        # Descend with the larger prefix through fixed, placing u at v.
        seed=big[:fixed]+tuple(
            tuple(v if y==u else y+fixed-u if y>u else y for y in c)
            for c in small[u:])
        validate(seed)
        assert seed[-1][r-1]==v
        weak=seed[:-1]+(seed[-1][:r-1]+(u,)+seed[-1][r:],)
        assert covers(weak,seed,range(1,len(seed)+1))
        z=expand(weak,1,limit=len(weak)+end-u)
        im=(*range(1,u),v,*range(fixed+1,len(z)+1))
        assert covers(goal,z,im)
    if old>k:
        v=len(small)
        z=room(goal,u,u+1,v,v+w,left.passive[u:],r)
        assert z==plug(attach(left.passive,small,u),prior,u,r)
    return True


def combine_at(p:Row,b:int,x:int,*,check:int|None=None):
    """Two independent segments with a suffix that avoids the interior."""
    if not 1<b<x<=len(p):
        return
    r=control(p[x-1])
    if r<2:
        return
    u=p[x-1][r-1]
    if not u<b or not sealed(p,u,x,r):
        return
    op=combine(p[:x],(u,b))
    if not op:
        return
    q=op.result+relative(p[x:],x+1,len(op.result)+1)
    if check is not None:
        op.verify(p[:x],check)
        validate(q)
    return op,q


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--cuts',nargs='+',required=True,type=int)
    cli.add_argument('--check',type=int,default=2)
    args=cli.parse_args()
    p=parse(' '.join(args.columns))
    validate(p)
    out=combine(p,args.cuts)
    if out:
        print(out.kind,matrix_text(out.result))
        print('passive',out.passive+1,'active',out.active+1)
        out.verify(p,args.check)
    else:
        print('no certificate')
