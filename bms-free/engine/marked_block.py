"""Separate the second-row references to a whole interval, then reduce a return.

Positions and parents start at 1. See marked-block.zh-CN.md.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import (Row, control, relative, chain, validate, covers, expand,
                     parse, matrix_text)
from marked_spans import spans, connected, repeat, bridge, fence


def sealed(p:Row,b:int,e:int,limit:int|None=None):
    """Past e only b (up to limit) may be addressed within [b,e]."""
    return not any(b<y<=e or (limit is not None and y==b and s>limit)
                   for col in p[e:] for s,y in enumerate(col,1))


class Block(NamedTuple):
    b:int
    e:int
    v:int
    t:int
    l:int
    result:Row

    def verify(self,p:Row,k:int=1):
        b,e,v,t,l,q=self
        n=len(p)
        d=e-b+1
        assert self==duplicate(p,b,e)
        validate(q)
        assert p[v-1][1]==b and connected(p,t,l)
        assert sealed(p,b,l,1)
        assert covers(p[:l],q[:l+d],(*range(1,b),*range(e+1,l+d+1)))
        m=control(p[-1])
        u=p[-1][m-1] if m else n
        target=expand(q,k)
        if l<n:
            z=expand(p,k)
            assert u<=b or u>l
            for i in range(k if u<=b else 0,-1,-1):
                off=i*(n-u)
                op=duplicate(z,b+off,e+off)
                assert op
                z=op.result
            assert z==target
        elif u==b:
            assert m>=2
            big=expand(p,k+1)
            assert covers(target,big,(*range(1,e+1),*range(n,len(big)+1)))
        elif u>b:
            assert u>e
            r=expand(p,k)
            big=expand(p,k+1)
            if u<=v:
                w=v+(k+1)*(n-u)
            else:
                h=bridge(p,t,u,k)
                big=repeat(big,t,len(r),h)
                w=len(r)+1+v-t
            seed=r+((b,b)+(0,)*(len(p[0])-2),)
            assert covers(seed,big,(*range(1,len(r)+1),w))
            upper=expand(seed,1)
            assert covers(target,upper,(*range(1,e+1),
                                        *range(len(r)+1,len(upper)+1)))
        else:
            z=expand(p,k+1)
            for i in range(k,-1,-1):
                off=i*(n-u)
                op=duplicate(z,b+off,e+off)
                assert op
                z=op.result
            assert z[:len(target)]==target
        return True


def duplicate(p:Row,b:int,e:int) -> Block|None:
    if not 1<=b<=e<len(p) or len(p[0])<2 or not sealed(p,b,e):
        return
    v=next((i for i in range(len(p),e,-1) if p[i-1][1]==b),None)
    if not v:
        return
    t,l=next((x,y) for x,y in spans(p,e) if x<=v<=y)
    head=(b,)+p[b-1][1:]
    w=e-b+1
    out=p[:e]+(head,)+relative(p[b:e],b,e+1)+tuple(
        tuple(y+w if y>e or y==b and i<=l else y for y in c)
        for i,c in enumerate(p[e:],e+1))
    return Block(b,e,v,t,l,out)


def can_raise(p:Row,b:int,x:int):
    """Prerequisites for replacing [b,x] by a single higher column."""
    if not 1<b<x<=len(p):
        return
    r=control(p[x-1])
    if r<2 or not sealed(p,b,x,r):
        return
    u=p[x-1][r-1]
    old=p[b-1][r-1]
    if not old<u<b or old and old not in chain(p,u,r-1):
        return
    if b not in chain(p,x,r-2) or u not in chain(p,b,r-2):
        return
    m=p[b-1][:r-1]+(u,)+p[x-1][r:]
    return r,u,p[:b-1]+(m,)


class Restore(NamedTuple):
    b:int
    x:int
    start:int           # relative to original D, or zero in a straight repetition
    end:int             # g in D, or the number of whole periods when start=0
    images:tuple[int,...]  # images of [b,x) in an expansion of D M
    result:Row

    def verify(self,p:Row,k:int=1):
        b,x,d,g,im,q=self
        assert self==restore(p,b,x,d,g,im)
        validate(q)
        r,u,short=can_raise(p,b,x)
        assert covers(short,p[:x],(*range(1,b),x))
        w=b-u
        pos=list(range(1,u))
        if not d:
            z=expand(short,(k+1)*(g+1)-1)
            for i in range(k+1):
                pos.extend(range(u+i*(g+1)*w,b+i*(g+1)*w))
                pos.extend(y+i*(g+1)*w for y in im)
        else:
            z=expand(short,2*k+1)
            cur=u
            for i in range(k+1):
                off=cur-u
                pos.extend(range(cur,cur+w))
                if i==k:
                    pos.extend(y+off for y in im)
                    break
                v=cur+w
                copies=2*(k-i)+1
                first=v+d-u
                last=cur+copies*w-1
                extra=last-first+1
                z=repeat(z,first,last,last+1)
                cut=v+g-u+extra
                pos.extend(y+off+(extra if y+off>=first else 0) for y in im)
                weak=z[:cut-1]+(z[cut-1][:r-1]+(v,)+p[x-1][r:],)
                assert covers(weak,z,range(1,cut+1))
                validate(weak)
                z=expand(weak,1,limit=cut+(copies-1)*w-1)
                cur=cut
        assert covers(expand(p[:x],k),z,pos),(p,self,k)
        return True


def restore(p:Row,b:int,x:int,d:int,g:int,images:tuple[int,...]):
    """A finite certificate for a repeated comparison, including a stored cut."""
    args=can_raise(p,b,x)
    if not args or len(images)!=x-b:
        return
    r,u,short=args
    w=b-u
    if d:
        if not u<d<=g<b or d not in chain(p,b,0) or u not in chain(p,g,r-1):
            return
        end=b+g-u
        big=expand(short,1)
    else:
        if g<1:
            return
        end=b+g*w
        big=expand(short,g+1,limit=end)
    pos=(*range(1,b),*images)
    if not images or images[-1]>=end or not covers(p[:x-1],big,pos):
        return
    # The image of b must still see the common low reattachments.
    if images[0]!=b and any(b not in chain(big,images[0],j) for j in range(r-1)):
        return
    if any(pos[y-1] not in chain(big,end,j) for j,y in enumerate(p[x-1][:r-1])):
        return
    return Restore(b,x,d,g,images,short+relative(p[x:],x+1,b+1))


def find_restore(p:Row,b:int,x:int,*,trials=128):
    """Explore bounded candidate embeddings. A failed search gives no comparison."""
    from itertools import combinations
    args=can_raise(p,b,x)
    if not args:
        return
    r,u,short=args
    w=b-u
    d=next((i for i in chain(p,b,0) if i>u and p[i-1][0]<=u),None)
    def goals():
        if d:
            for g in range(max(d,u+x-b),b):
                if u in chain(p,g,r-1):
                    yield d,g,b+g-u
        for n in range(1,x-b+1):
            if n*w>=x-b:
                yield 0,n,b+n*w
    for start,g,stop in goals():
        for im in combinations(range(b,stop),x-b):
            if trials<=0:
                return
            trials-=1
            if op:=restore(p,b,x,start,g,im):
                return op


def rooted(p:Row,a:int,b:int):
    return a<=b and all(p[j-1][0]>=a for j in range(a+1,b+1))


class Flat(NamedTuple):
    b:int
    x:int
    clone:Block|None
    separate:bool
    front:Row
    recovered:Restore|None
    result:Row

    @property
    def kind(self):
        return ('flat'+('-fence' if self.separate else '')+
                ('-copy' if self.clone else ''))

    def verify(self,p:Row,k:int=1):
        from marked_return import Projection,verify_projection
        from marked_high import skip,Skip
        from parents import lower
        b,x,dup,sp,front,rec,q=self
        assert self==flat(p,b,x)
        validate(q)
        r,u,_=can_raise(p,b,x)
        z=p
        if dup:
            dup.verify(p,k)
            z=dup.result
        assert sealed(z,b,x,1)
        old=z[:x]
        if sp:
            f=fence(old,b,r+1)
            assert f and f.l==x
            f.verify(old,k)
            old=f.result
        end=len(old)
        assert sealed(old,b,b,r) and rooted(old,b+1,end)
        head=(u,)*(r-1)+old[u-1][r-1:]
        raised=old[:b-1]+(head,)+old[b:]
        validate(raised)
        assert covers(old,raised,range(1,end+1))
        witness=lower(old)
        assert covers(raised[:b],witness,(*range(1,b),end))
        width=len(front)-u
        # The odd seams serve as the intervening b's.
        pos=list(range(1,u))
        for i in range(k+1):
            v=u+2*i*width
            pos.extend(range(v,v+b-u))
            pos.append(v+width)
            pos.extend(range(v+width+b-u,v+2*width))
        assert covers(expand(raised,k),expand(front,2*k+1),pos)
        # Insert K in each block for the reverse direction.
        data=Skip(end,b,r,u,(),(),b+1,end,False,False)
        op=Projection('flat',b+1,b,tuple(range(b+1,end)),front)
        verify_projection(raised,data,op,k)
        out=front+relative(z[x:],x+1,len(front)+1)
        validate(out)
        if rec:
            rec.verify(out,k)
            assert rec.result==q
        else:
            assert out==q
        return True


def flat(p:Row,b:int,x:int):
    """Collapse a return whose skipped column has all its low edges at u.

    Every internal column after b must address the same interval or positions
    before u. The ending edge to u is the distinguished exception.
    """
    args=can_raise(p,b,x)
    if not args or x<=b+1:
        return
    r,u,_=args
    if p[b-1][:r-1]!=(u,)*(r-1) or p[x-1][0]<=b:
        return
    if any(u<=y<b for c in p[b:x-1] for y in c):
        return
    if any(y and y not in chain(p,u,j) for j,y in
           enumerate(p[b-1][r-1:],r-1)):
        return
    dup=duplicate(p,b,x)
    z=dup.result if dup else p
    old=p[:x]
    sp=any(b in c[r:] for c in old[b:])
    if sp:
        f=fence(old,b,r+1)
        if not f or f.l!=x:
            return
        old=f.result
    if not rooted(old,b+1,len(old)):
        return
    front=p[:b-1]+tuple(tuple(y-1 if y>b else u if y==b else y for y in c)
                         for c in old[b:])
    if front<=p[:len(front)]:
        return
    out=front+relative(z[x:],x+1,len(front)+1)
    try:
        validate(out)
    except ValueError:
        return
    if not dup:
        return Flat(b,x,None,sp,front,None,out)
    g=len(front)
    a=g+1
    # In the expanded copy, the image of b is either its seam or the new fence.
    body=tuple(a+i-u for i in range(b+int(sp),g))
    im=((a+b-u) if sp else a,)+body
    rec=restore(out,a,a+x-b,b,g,im)
    if not rec:
        return
    return Flat(b,x,dup,sp,front,rec,rec.result)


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
    op=flat(p,args.b,args.x) or find_restore(p,args.b,args.x)
    if op:
        op.verify(p,args.check)
        print(op.kind if isinstance(op,Flat) else 'restore',matrix_text(op.result))
    else:
        print('no block certificate')
