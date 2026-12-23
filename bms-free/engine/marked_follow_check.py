"""Explicit index tests for the two bounds with a later high reference."""
from __future__ import annotations

from parents import (Row, chain, control, covers, expand, lower, relative, validate,
                     standard)
from marked_follow import Follow, append_copies, insert
from marked_context_check import supply
from marked_linked import stored
from marked_return import plug, exact
from marked_power import trim, project_test
from marked_spans import repeat, connected, fence
from marked_block import sealed


def inserted(p:Row,u:int,e:int,r:int,count:int,k:int):
    q=insert(p,u,e,r,count)
    validate(q)
    n=len(p)
    size=e+1-u
    shift=size*count
    assert covers(p,q,(*range(1,e+1),*range(e+1+shift,len(q)+1)))
    v=next(i for i in range(e+1,n+1) if p[i-1][r]==u)
    h=control(p[-1])
    target=expand(q,k)
    if v==n and h==r+1:
        assert all(u not in c[r:] for c in p[e:-1])
        w=n-u
        top=expand(p,(k+1)*(count+1)-1)
        ids=list(range(1,u))
        for i in range(k+1):
            first=u+i*(count+1)*w
            for j in range(count):
                ids.extend(range(first+j*w,first+j*w+size))
            ids.extend(range(first+count*w,first+(count+1)*w))
        assert covers(target,top,ids)
    else:
        start=expand(p,k+int(v==n))
        steps=k+1 if h and p[-1][h-1]<=u else 1
        for i in range(steps-1,-1,-1):
            d=(n-p[-1][h-1])*i
            start=insert(start,u+d,e+d,r,count)
            assert start
        assert start[:len(target)]==target
    return True


def grow_power(raw:Row,src:int,top:Row,op:Follow,k:int):
    """One step of the iteration on forest exponents after a full P."""
    p=op.last
    x,b,r,u=op.info[:4]
    z=raw
    if p.protected:
        sep=fence(z,src,r+1)
        assert sep and sep.l==len(raw)
        z=sep.result
    n=len(z)
    start=src+p.d-b
    s=p.row
    hit=start+p.escape-x-1
    h=top+relative(p.result[x-1:],x,len(top)+1)
    old,nxt=expand(h,k),expand(h,k+1)
    mid=plug(z,old,u,r)
    end=len(mid)
    assert mid[-1][s-1]==n and control(mid[-1])==s
    extra=expand(mid,2)
    assert connected(extra,start,end+end-n)
    dup=repeat(extra,start,end,end+end-n)[:end]
    assert dup==lower(mid)
    head=z[src-1][:r-1]+z[u-1][r-1:]
    ins=z[:src-1]+(head,)+relative(old[u:],u,src)
    validate(ins)
    weak=trim(dup,end,s,src)
    assert covers(weak,dup,range(1,end+1))
    assert project_test(ins,weak,src,n,s,tuple(range(n+1,end+1)),k)
    final=ins+relative(mid[start-1:],start,len(ins)+1)
    validate(final)
    last=hit+len(ins)+1-start
    weak=trim(final,last,s,u)
    assert covers(weak,final,range(1,last+1))
    assert project_test(nxt,weak,u,src,s,tuple(range(src+1,last+1)),k)
    return True


def right(p:Row,op:Follow,k:int,*,child=0,level=0):
    """Q is bounded by one additional copy of P."""
    x,b,r,u=op.info[:4]
    p=p[:x]
    if child:
        assert u<child<=b
        top=expand(p+((child,)+(0,)*(len(p[0])-1),),1)
        src=b+x+1-child
    else:
        top=append_copies(p,u,level or r)
        src=b+x+1-u
    raw=trim(top,len(top),r,u)
    assert covers(raw,top,range(1,len(raw)+1))
    got=supply(op,raw,p,src,u,k)
    target=p+relative(op.front[b:],b+1,x+1)
    if op.last.power:
        assert got==target[:-1]
        assert grow_power(raw,src,p,op,k)
    else:assert got==target
    assert covers(op.front,target,(*range(1,b),*range(x,len(target)+1)))
    return True


def frame(op:Follow,level=0):
    """Two extra copies, stopping in the third at the raised b, cut back at u."""
    x,b,r,u=op.info[:4]
    q=op.front
    step=len(q)-u+1
    big=append_copies(q,u,level or r,2)
    y=b+2*step
    z=trim(big,y,r,u)
    validate(z)
    assert covers(z,big,range(1,y+1))
    return z


def left(p:Row,op:Follow,k:int,*,z=None,step=None):
    """Recover one original period followed by a saved K[k]."""
    x,b,r,u=op.info[:4]
    p=p[:x]
    q=op.front
    v=op.last
    if z is None:
        step=len(q)-u+1
        z=frame(op)
    y=len(z)
    assert y==b+2*step
    w=y-u
    src=y+step
    later=y+w
    full=expand(z,k+3)
    top=expand(z,k+2)
    m=len(top)
    assert connected(full,src,m+1)
    copies=repeat(full,src,m,m+1)
    count=len(q)-b-int(v.power)
    take=q[b:b+count]
    arm=relative(take,b+1,m+1)
    arm=tuple(tuple(y if i==u else i for i in c) for c in arm)
    long=top+arm
    validate(long)
    ids=(*range(1,m+1),*range(m+2+b-u,m+2+b-u+count))
    assert covers(long,copies,ids)
    saved=expand(z,k)
    c=(y,)*(r-1)+z[u-1][r-1:]
    buf=(c,)+relative(saved[u:],u,later)
    weak=top[:later-1]+buf+arm
    validate(weak)
    assert covers(weak,long,range(1,len(weak)+1))
    # Keep the first shifted S after y as a source of the guard F.
    last=y+b-u
    keep=top[:last]
    assert keep[-1][r-1]==y and control(keep[-1])==r
    assert all(not last>=i>y for a in buf+arm for i in a if i<later)
    S=q[:b]
    times=1+(x-b)//(b-u)
    source=expand(keep,times)
    base=expand(S,times)
    old_guard=stored(p,b)
    assert standard(old_guard) and exact(old_guard,base,check=True)
    def image(i):
        return i if i<u else i+y-b
    ix=tuple(map(image,range(1,len(base)+1)))
    assert covers(base,source,ix)
    def align(i):
        return i if i<u else i+y-b
    guard=keep[:y-1]+(keep[y-1][:r-1]+tuple(map(align,old_guard[b-1][r-1:])),)
    guard+=tuple(tuple(map(align,a)) for a in old_guard[b:])
    assert covers(old_guard,guard,tuple(map(image,range(1,x+1))))
    # Restore the original local interval after the reserved copy.
    dest=len(guard)+1
    before=guard+relative(buf,later,dest)
    validate(before)
    local=v.local.original
    if v.power:
        early=trim(local,v.escape,v.row,b)
        assert exact(v.local.result,early,check=True)
    else:early=v.local.result
    def move(i):
        return image(i) if i<=x else len(before)+i-x
    moved=before+tuple(tuple(map(move,a)) for a in early[x:])
    validate(moved)
    assert moved==before+relative(arm,m+1,len(before)+1)
    restored=before+tuple(tuple(map(move,a)) for a in local[x:])
    validate(restored)
    assert restored[-1][r-1]==y and control(restored[-1])==r
    # One more actual expansion supplies the next head from buf.
    out=expand(restored,1)
    target=plug(p,saved,u,r)
    fixed=tuple(map(image,range(1,b if v.protected else v.d)))
    chosen=(*fixed,*range(len(before)+1,len(restored)))
    assert len(chosen)==x-1
    start=dest+len(restored)-y
    finish=tuple(range(start,start+len(saved)-u+1))
    assert covers(target,out,(*chosen,*finish))
    # Keep both full earlier copies and put only the last control back at u.
    oldp=z[:y-1]+relative(p[b-1:],u,y-b+u)
    oldp=trim(oldp,len(oldp),r,u)
    validate(oldp)
    full_target=plug(oldp,saved,u,r)
    assert covers(full_target,out,(*range(1,y),*chosen[b-1:],*finish))
    return True


def check(p:Row,op:Follow,k:int=1):
    x,b,r,u=op.info[:4]
    validate(p)
    validate(op.result)
    assert standard(stored(p[:x],b))
    assert x>=b+2 and op.result>p
    assert right(p,op,k) and left(p,op,k)
    assert sealed(p,b,x,r)
    from marked_follow import route
    way=route(p,op.info)
    if way=='group':
        a=next(c[0] for c in p[x:] if u<c[0]<=b)
        assert right(p,op,k,child=a)
        assert grouped(p,op,k)
        return True
    if way=='deep':
        from marked_context_check import secondary,unused,release
        steps=tuple(release(p,op,check=k))
        out=tuple(release(p,op,output=True,check=k))
        assert tuple(s.kind for s in steps)==tuple(s.kind for s in out)
        assert 'deep' in [s.kind for s in steps]
        for t in steps:
            assert secondary(p,op,t,k)
        for t in out:
            assert unused(p,op,t,k)
        p=steps[-1].result
        q=out[-1].result
        assert q==op.front+relative(p[x:],x+1,len(op.front)+1)
    else:
        assert way=='sealed'
        q=op.result
    level=max(j for c in p[x:] for j,t in enumerate(c) if t==u)
    assert level>=r
    assert inserted(p,u,x,level,1,k)
    assert inserted(q,u,len(op.front),level,2,k)
    if level>r:
        assert right(p,op,k,level=level)
        assert left(p,op,k,z=frame(op,level),step=len(op.front)-u+1)
    return True

def grouped(p:Row,op:Follow,k:int):
    """Only when the first high witness is the last column, cutting at u.

    Three whole copies in the source are used for each target period.
    A suffix reference strictly after u goes to the last copy.
    The two returns in the last copy and the references to u from
    the suffix still cut at the first head.
    """
    x,b,r,u=op.info[:4]
    q=op.result
    m=control(p[-1])
    assert m>r and p[-1][m-1]==u and all(u not in c[r:] for c in p[x:-1])
    size=len(op.front)
    d=len(q)-u
    begin=expand(q,2)
    y=b+2*d
    z=trim(begin,y,r,u)
    validate(z)
    v=p[b-1:x]
    big=z[:y-1]+relative(v,u,u+2*d)
    big=trim(big,len(big),r,u)
    small_tail=relative(p[x:],u+1,u+1+2*d)
    big+=small_tail
    end=z+relative(small_tail,x+1+2*d,y+1)
    validate(big)
    validate(end)
    assert sealed(big,y,x+2*d,r) and sealed(end,y,y,r)
    assert covers(p,big,(*range(1,u+1),*range(u+1+2*d,len(big)+1)))
    assert left(p,op,k,z=z,step=d)
    target=expand(p,k)
    image=expand(big,k)
    for_i=lambda i: u+i*(len(big)-u)
    ids=(*range(1,u),*(pos for i in range(k+1) for pos in
             (for_i(i),*range(for_i(i)+1+2*d,for_i(i+1)))))
    assert covers(target,image,ids)
    got=expand(end,k)
    source=expand(q,3*k+2)
    ids=(*range(1,u),*(j for i in range(k+1) for j in
         (*range(u+3*d*i,y+1+3*d*i),*range(1+size+2*d+3*d*i,u+3*d*(i+1)))))
    assert covers(got,source,ids)
    return True


def copies(p:Row,op:Follow,k:int):
    """Rebuild each call of the suffix induction with its new background."""
    x,b,r,u=op.info[:4]
    q=op.result
    size=len(op.front)
    m=control(p[-1])
    last=next(i for i in range(x+1,len(p)+1) if u in p[i-1][r:])==len(p)
    a=q[-1][m-1] if m else len(q)
    assert not last or m>r and a<u
    z=expand(q,k+int(last))
    count=k+1 if a<=b else 1
    for j in range(count-1,-1,-1):
        delta=j*(len(q)-a)
        def f(i):
            return i if i<a else i+delta
        y=f(b)
        assert covers(p[:b-1],z,tuple(map(f,range(1,b))))
        assert all(not t or f(t) in chain(z,y,h) for h,t in enumerate(p[b-1][:r-1]))
        assert z[y-1][r-1:]==tuple(map(f,op.info.high[r-1:]))
        assert sealed(z,y,size+delta,r)
        assert any(f(u) in c[r:] for c in z[size+delta:])
        assert z[y:size+delta]==tuple(tuple(map(f,c)) for c in op.front[b:])
        new=z[y-1][:r-1]+tuple(map(f,p[b-1][r-1:]))
        z=z[:y-1]+(new,)+tuple(tuple(map(f,c)) for c in p[b:x])+relative(
            z[size+delta:],size+delta+1,x+delta+1)
        validate(z)
    target=expand(p,k)
    assert z[:len(target)]==target
    return True
