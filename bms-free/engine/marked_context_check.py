"""Finite placements for marked-context.zh-CN.md.

The indices count actual turns of the simulation. The checks are for
debugging the constructions. Rank comparisons for all indices are in
the accompanying mathematical argument.
"""
from __future__ import annotations

from parents import (Row, chain, control, covers, expand, lower, relative,
                     standard, validate)
from marked_block import sealed
from marked_context import Shift, Rewrite, release, outside
from marked_linked import reanchor, constant, stored as guard
from marked_linked_check import image, high_room
from marked_return import exact, plug
from marked_spans import connected, repeat, fence
from marked_power import trim, project_test


def after(p:Row,old:int,head:int,start:int,root:int):
    """Reattach p[old-1:] at start. The external address head goes to root."""
    return reanchor(relative(p[old-1:],old,start),head,root)


def expose(z:Row,c:int,level:int,old_u:int=0):
    """A high child of c, or one extra high step through old_u."""
    h=len(z[0])
    large=z+(constant(c,level+1,h),)
    lifted=expand(large,1)
    if not old_u:return lifted
    tip=z+((c,)*level+(old_u,)+(0,)*(h-level-1),)
    assert covers(tip,lifted,range(1,len(tip)+1))
    return expand(tip,1)


def supply(op:Rewrite,raw:Row,top:Row,src:int,anchor:int,k:int):
    """Extract W_b without its optional first-row repetition control.

    top is a long stored prefix. Its anchor is the first seam of a copy
    of M. raw after top supplies the earlier, unchanged active part of P.
    """
    part=op.last
    x,b,r,u=op.info[:4]
    m=len(top)
    start=src+part.d-b
    assert raw[:m]==top and raw[-1][r-1]==anchor
    assert len(raw)-src==x-b
    assert not raw[src-1][r-1] or raw[src-1][r-1] in chain(raw,anchor,r-1)
    assert all(anchor in chain(raw,src,j) for j in range(r-1))
    z=raw
    if part.protected:
        sep=fence(raw,src,r+1)
        assert sep and sep.l==len(raw)
        z=sep.result
    assert start<=len(z)-1
    assert not any(src<t<start or (t==src and j>r)
                   for c in z[start-1:] for j,t in enumerate(c,1))
    post=part.representative()
    target=top+after(post[:-1] if part.power else post,x,u,m+1,anchor)
    validate(target)
    word=relative(top[anchor:],anchor,src)
    w=len(z)-anchor
    if part.power:
        # Use the earlier copy through the first escaping edge.
        s=part.row
        length=part.escape-x
        whole=expand(z,1)
        whole=high_room(whole,src,start,len(z),src+w,word,r)
        end=src+len(word)+length
        weak=trim(whole,end,s,anchor)
        assert covers(weak,whole,range(1,end+1))
        ids=tuple(range(src+1,end+1))
        assert project_test(target,weak,anchor,src,s,ids,k)
    else:
        positions=image(part,x+1)
        assert positions[-1]==part.j+int(part.protected)
        if len(positions)==1:
            assert covers(target,raw,(*range(1,m+1),len(raw)))
            return target
        # Every copy of src gets all of top beyond anchor, recovered
        # from the next seam. No incidence from the chosen W_b is lost.
        whole=expand(z,k+1)
        ids=[]
        for turn in range(k,-1,-1):
            off=turn*w
            root=src+off
            word=relative(top[anchor:],anchor,root)
            delta=len(whole)
            whole=high_room(whole,root,start+off,len(z)+off,root+w,word,r)
            ids=[*range(root,root+m-anchor+1),
                 *(root+m-anchor+1+a-part.d for a in positions[:-1]),
                 *(a+len(whole)-delta for a in ids)]
        assert covers(expand(target,k),whole,(*range(1,anchor),*ids))
    return target


def secondary(p:Row,op:Rewrite,t:Shift,k:int):
    """Recover the original arm after the shortened second occurrence."""
    x,b,r,u=op.info[:4]
    h=len(p[0])
    z=t.full[:t.end]
    v=op.v
    y=t.anchor
    short=t.result[:y]
    cut=short[-1][r-1]
    assert short==z[:y-1]+(z[y-1][:r-1]+(cut,)+op.info.high[r:],)
    assert u<v<=b<y
    assert covers(short,z,(*range(1,y),len(z)))
    f=guard(p[:x],b)
    orig=p[:b-1]+(op.info.high,)
    times=1+(x-b)//(b-u)
    assert exact(f,expand(orig,times),check=True)
    w=y-cut
    j=times+1+k
    top=expand(short,j)
    full=expand(short,j+1)
    d=v if t.kind in ('repeat','duplicate') else v+y-b
    assert d in chain(short,y,0) and cut<d
    assert connected(full,d+w,len(top)+1)
    big=repeat(full,d+w,len(top),len(top)+1)
    if t.kind in ('deep','high'):
        boosted=top+(constant(y,r+1,h),)
        assert covers(boosted,big,range(1,len(boosted)+1))
        higher=expose(top,y,r,u if t.kind=='high' else 0)
        shift=len(top)+1-u
        raw=trim(higher,x+shift,r,y)
        assert covers(raw,higher,range(1,len(raw)+1))
        src=b+shift
    else:
        raw=big[:len(top)+x-v+1]
        src=len(top)+1+b-v
    assert raw[:len(top)]==top
    got=supply(op,raw,top,src,y,k)
    part=op.last
    original=part.local.original
    lifted=trim(original,part.escape,part.row,b) if part.power else part.local.result
    assert exact(part.local.result,lifted,check=True)
    assert got==top+after(lifted,x+1,b,len(top)+1,y)
    # Recover F before the stored copy. The first y positions stay put.
    move=(*range(1,t.start),*range(x+1,y+1))
    assert len(move)==b
    # A higher seam may require a genuine descent, not just row ancestry.
    assert covers(f[:b-1],top,move[:-1])
    hi=orig[:-1]+(orig[-1][:r-1]+p[u-1][r-1:],)
    assert covers(hi,top,move)
    assert exact(f[:b],hi,check=True)
    base=expand(short,times)
    pos=(*range(1,u),*(a+c*w for c in range(times+1) for a in move[u-1:b-1]))
    assert covers(expand(orig,times),base,pos)
    def map_guard(i):
        return 0 if not i else move[i-1] if i<=b else y+i-b
    g=base[:y-1]+(base[y-1][:r-1]+tuple(map(map_guard,f[b-1][r-1:])),)
    g+=tuple(tuple(map(map_guard,c)) for c in f[b:])
    assert covers(f,g,(*move,*range(y+1,len(g)+1)))
    old=expand(short,k)
    saved=len(base)+1
    seam=constant(y,r-1,h)[:r-1]+short[cut-1][r-1:]
    buf=(seam,)+relative(old[cut:],cut,saved)
    weak=base+buf
    assert covers(weak,top,range(1,len(weak)+1))
    saved=len(g)+1
    stored=g+relative(buf,len(base)+1,saved)
    assert covers(f,stored,(*move,*range(y+1,len(g)+1)))
    # The upper arm is restored by inverse local contraction. In a
    # forest case the required strict descent was checked above.
    def remap(i):
        return map_guard(i) if i<=x else len(stored)+i-x
    arm=stored+tuple(tuple(map(remap,c)) for c in original[x:])
    validate(arm)
    assert arm[-1][r-1]==y
    after_one=expand(arm,1)
    target=plug(z,old,cut,r)
    first=len(stored)+1
    if part.protected:
        fixed=(*range(1,y),*range(first,len(arm)))
    else:
        fixed=(*range(1,y+part.d-b),*range(first,len(arm)))
    assert len(fixed)==len(z)-1
    dest=saved+len(arm)-y
    mask=(*fixed,*range(dest,dest+len(old)-cut+1))
    assert covers(target,after_one,mask)
    return True


def unused(p:Row,op:Rewrite,t:Shift,k:int):
    """A later reference to the second prefix makes its extra V deletable."""
    x,b,r,u=op.info[:4]
    v=op.v
    first=len(op.front)
    y=t.anchor
    if t.end==y:return True
    assert op.kind in ('right','forest')
    z=t.result
    d=z[:y]
    assert sealed(t.full,y,t.end)
    h=len(p[0])
    if t.kind=='high':
        from marked_block_high import add
        assert add(z,first+1,y,r+2,check=k)
        lifted=expose(d,first+1,r,u)
        ids=(*range(1,y+1),*range(y+1+b+1-u,y+1+first+1-u))
        assert covers(t.full[:t.end],lifted,ids)
        return True
    a=next(c[0] for c in z[y:] if first<c[0]<=y)
    assert u<v<=b<first<a<=y
    low=d+((a,)+(0,)*(h-1),)
    big=expand(low,1)
    if t.kind=='deep':
        assert a<=v+y-b
        boosted=d+(constant(u,r+1,h),)
        assert covers(boosted,big,(*range(1,y+1),y+1+v+y-b-a))
        lifted=expand(boosted,1)
        ids=(*range(1,y+1),*range(y+1+b+1-u,y+1+first+1-u))
        assert covers(t.full[:t.end],lifted,ids)
        return True
    assert v in chain(z,y,0) and z[y-1][r-1]==u
    mid=d+((v,)+(u,)*(r-1)+(0,)*(len(p[0])-r),)
    assert covers(mid,big,(*range(1,y+1),len(big)))
    whole=expand(mid,2)
    w=len(mid)-u
    end=len(expand(mid,1))
    assert connected(whole,v+w,end+1)
    out=repeat(whole,v+w,end,end+1)
    ids=(*range(1,u),*range(u+w,y+w+1),*range(end+1+b+1-v,end+1+first+1-v))
    assert covers(t.full[:t.end],out,ids)
    return True


def check(p:Row,op:Rewrite,k:int=1,*,with_primary:bool=True):
    assert k>=0
    validate(p)
    validate(op.result)
    x,b,r,u=op.info[:4]
    assert standard(guard(p[:x],b))
    if op.kind=='direct':return True
    d=op.decision
    assert d.parts[-1].i==b
    from marked_return import first_child
    for part in d.parts:
        root=first_child(p,part.j,part.i)
        assert part.protected==(r<len(p[0]) and p[root-1][r]==part.i)
    assert op.result>p
    assert op.result==op.front+relative(p[x:],x+1,len(op.front)+1)
    if with_primary:
        from marked_primary_check import primary
        assert primary(p,op,k)
    if sealed(p,u,x,r):return True
    left=tuple(release(p,op,check=k))
    right=tuple(release(p,op,output=True,check=k))
    assert tuple(t.kind for t in left)==tuple(t.kind for t in right)
    for t in left:
        validate(t.result)
        assert secondary(p,op,t,k)
    for t in right:
        validate(t.result)
        assert unused(p,op,t,k)
    z=left[-1].result if left else p
    w=right[-1].result if right else op.result
    if outside(p,op.info,op.v):assert sealed(z,op.v,x,1)
    else:assert sealed(z,u,x,r+1)
    assert w==op.front+relative(z[x:],x+1,len(op.front)+1)
    return True
