"""Equirank reductions for a marked non-nearest return.

See marked-return.zh-CN.md. All indices passed by the caller are 1-based.
Inputs use absolute parent addresses. A miss is reported explicitly.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import (Row, Column, control, chain, relative, validate, covers,
                     standard, expand, compressed_path, replay_compressed,
                     parse, matrix_text)
from marked_high import Skip, skip, raise_skip
from marked_prefix import ordinary_front, ordinary
from marked_spans import fence, spans, connected, repeat
from ordinary_general import locate, step


def exact(smaller: Row, larger: Row, *, check=False) -> bool:
    """A certificate of real descent. Negative results are never used as order."""
    if smaller > larger:
        return False
    moves = compressed_path(smaller, larger, count=check)
    if moves is None:
        return False
    if check:
        assert replay_compressed(larger, smaller, moves) == smaller
    return True


def simple(p: Row, a: Skip, *, check: int | None = None) -> Row:
    """X has b as first parent. The suffix may still point to b at rows <=r."""
    x,b,r,u,m,_,_,_,_,_=a
    if a.level(p)!='tight' or p[x-1][0]!=b:
        raise ValueError("expected a direct return")
    q=p[:b-1]+(m,)
    out=q+relative(p[x:],x+1,b+1)
    if check is not None:
        validate(out)
        assert standard(p[:x-1]) and p[x-1][:r-1]==(b,)*(r-1)
        assert not any(b<y<=x or (y==b and j>r)
                       for c in p[x:] for j,y in enumerate(c,1))
        assert covers(q,p[:x],(*range(1,b),x))
        verify_simple(p[:x],q,a,check)
    return out


def verify_simple(p: Row, q: Row, a: Skip, k: int):
    """Rebuild the k+1 groups, their weakened seams and the restoring descent."""
    u,b,r=a.u,a.b,a.r
    w=b-u
    m=max(1,(len(p)-b+w-1)//w)
    chunk=expand(q,m)
    assert chunk[:b]==p[:b] and exact(p[:-1],chunk,check=True)
    width=(m+1)*w
    big=expand(q,(k+1)*(m+1)-1)
    assert len(big)==u-1+width*(k+1)
    parts=[]
    for i in range(k+1):
        block=relative(chunk[u-1:],u,u+width*i)
        if i:
            head=(b+(i-1)*width,)*(r-1)+block[0][r-1:]
            block=(head,)+block[1:]
        parts.append(block)
    weak=p[:u-1]+sum(parts,())
    assert covers(weak,big,range(1,len(weak)+1))
    target=expand(p,k)
    for i in reversed(range(k+1)):
        off=width*i
        fixed=b+off
        pos=(*range(1,u),*range(u+off,fixed+1))
        assert covers(p[:b],weak[:fixed],pos)
        assert weak[fixed:u-1+off+width]==relative(chunk[b:],u,u+off)
        rest=weak[u-1+off+width:]
        assert not any(fixed<y<u+off+width for col in rest for y in col)
        weak=weak[:fixed]+relative(p[b:-1],u,u+off)+relative(
            rest,u+off+width,len(p)+off)
    assert weak==target


def plug(p: Row, q: Row, u: int, r: int) -> Row:
    """Attach q's u-th column at the next seam of the terminal program p."""
    if len(q)<u or q[:u-1]!=p[:u-1] or q[u-1][:r-1]!=p[u-1][:r-1]:
        raise ValueError("incompatible boundary")
    return p[:-1]+(p[-1][:r-1]+q[u-1][r-1:],)+relative(q[u:],u,len(p))


def unroll(q: Row, d: int) -> Row:
    """d whole copies, retaining a translated terminal column."""
    m=control(q[-1])
    if not m or d<0:
        raise ValueError("cannot unroll")
    v=q[-1][m-1]
    return expand(q,d)+relative(q[-1:],v,v+d*(len(q)-v))


def same_cycle(a: Row, b: Row, u: int, r: int) -> bool:
    if len(a)>len(b):
        a,b=b,a
    if len(a)==len(b):
        return a==b
    m=control(a[-1])
    if not m or a[-1][m-1]<u or a[-1][m-1]==u and m<r:
        return False
    d,rest=divmod(len(b)-len(a),len(a)-a[-1][m-1])
    return not rest and unroll(a,d)==b


class Projection(NamedTuple):
    kind: str
    start: int
    prefix: int
    ids: tuple[int,...]
    result: Row


def first_child(p:Row,x:int,b:int) -> int:
    if p[x-1][0]==b:
        return x
    return next(i for i in chain(p,x,0) if p[i-1][0]==b)


def images(p:Row, a:Skip, t:int, j:int, ids:tuple[int,...]) -> Row:
    """u is mapped to b. K=[u+1,j) is optionally inserted just after b."""
    u,b,r=a.u,a.b,a.r
    new={i:i for i in range(1,u)}
    new[b]=u
    new.update((old,i) for i,old in enumerate(ids,j))
    tail=[]
    for idx in ids+(len(p),):
        out=[]
        for s,y in enumerate(p[idx-1],1):
            if idx==len(p) and s>=r:
                val=u if s==r else 0
            elif y in new:
                val=new[y]
            else:
                val=next((new[v] for v in chain(p,idx,s-1) if v in new),0)
            out.append(val)
        tail.append(tuple(out))
    return p[:j-1]+tuple(tail)


def projections(p:Row, a:Skip, *, check:int|None=None):
    """Candidates bounded by p, with or without K. Terminal p only."""
    x,b,r,u,m,_,_,_,_,_=a
    assert len(p)==x and a.level(p)=='tight'
    seen=set()
    for i in chain(p,x,r-2):
        if i<=u:
            break
        if i>b:
            continue
        col=p[i-1][:r-1]+(u,)+m[r:]
        q=p[:i-1]+(col,)
        if check is not None:
            validate(q)
            assert covers(q,p,(*range(1,i),x))
        seen.add(q)
        yield Projection('raise',i,0,(),q)
    t=first_child(p,x,b)
    if t==x:
        return
    for insert in (False,True):
        if insert and b==u+1:
            continue
        z=p
        first=t
        kind='path' if not insert else 'insert'
        if insert and any(b in c[r:] for c in p[t-1:]):
            sep=fence(p,b,r+1)
            if not sep:
                continue
            if check is not None:
                sep.verify(p,check)
            z=sep.result
            first=b+1
            kind='insert-fence'
        full=tuple(range(first,len(z)))
        path=tuple(reversed(tuple(v for v in chain(z,len(z),0) if v>=first)))
        for j in (range(b,u+1,-1) if insert else (u+1,)):
            for ids in dict.fromkeys((full,path)):
                q=images(z,a,first,j,ids)
                if q in seen:
                    continue
                try:
                    validate(q)
                except ValueError:
                    continue
                seen.add(q)
                op=Projection(kind,first,j,ids,q)
                if check is not None:
                    verify_projection(z,a,op,check)
                yield op


def verify_projection(p:Row, a:Skip, op:Projection, k:int):
    """Here p already includes a separator, if any. Construct the cofinal map."""
    t,j,ids,q=op.start,op.prefix,op.ids,op.result
    x,b,r,u=len(p),a.b,a.r,a.u
    w=x-u
    size=j-u-1
    work=expand(p,k+int(bool(size)))
    stride=w
    if size:
        stride=w+size-(t-b-1)
        for i in reversed(range(k+1)):
            off=w*i
            v=b+off
            first=t+off
            seam=x+off
            end=seam+size
            long=repeat(work,first,end,b+off+w)
            piece=relative(p[u:j-1],u,v)
            small=long[:v]+piece
            assert covers(small,long[:end],(*range(1,v),*range(seam,end+1)))
            tail=long[end:]
            assert not any(v<y<=end or (y==v and s>r)
                           for c in tail for s,y in enumerate(c,1))
            work=small+relative(tail,end+1,v+size+1)
            validate(work)
    pos=list(range(1,u))
    for i in range(k+1):
        head=b+stride*i
        first=head+size+1 if size else t+w*i
        pos.extend(range(head,head+size+1))
        pos.extend(first+old-t for old in ids)
    assert covers(expand(q,k),work,pos),(p,q,op,k)
    return True


class Edge(NamedTuple):
    kind: str
    before: Row
    after: Row


class Match(NamedTuple):
    tag: str
    left: tuple[Edge,...]
    right: tuple[Edge,...]


class Return(NamedTuple):
    kind: str
    result: Row
    lower: Projection | None = None
    path: tuple[Edge,...] = ()
    upper: Match | None = None


def walk(p:Row,u:int,r:int,*,steps=48,width=128,check:int|None=None):
    """Only comparisons invariant under the forward substitution are allowed."""
    from marked_local import local_body,local_sibling,relative_front
    yield p,()
    path=[]
    for _ in range(steps):
        hit=locate(p)
        if not hit:
            return
        x=hit[0]
        out=None
        if ordinary(p[:x]):
            gen=step(p[:x])
            if gen.a>u or gen.a==u and gen.s>=r:
                op=ordinary_front(p,x,check=check)
                tag,out=op.kind,op.result
            elif u>1:
                op=local_body(p,u,r,check=check)
                if op:
                    tag,out='local-'+op.kind,op.result
        else:
            a=skip(p,x)
            if a and a.b>u:
                op=raise_skip(p,a,check=check)
                if op:
                    tag,out=op.kind,op.result
                elif p[x-1][0]==a.b:
                    tag,out='direct',simple(p,a,check=check)
        if out is None and u>1:
            op=relative_front(p,u,r,check=check)
            if op:
                tag,out=op.kind,op.result
        if out is None and u>1:
            op=local_sibling(p,u,r,check=check)
            if op:
                tag,out='local-sibling',op.result
        if out is None or len(out)>width:
            return
        assert out>p and out[:u-1]==p[:u-1] and out[u-1][:r-1]==p[u-1][:r-1]
        if check is not None:
            validate(out)
        path.append(Edge(tag,p,out))
        p=out
        yield p,tuple(path)


def upper(p:Row, q:Row, u:int, r:int, *, steps=48,width=128,check:int|None=None,
          ceiling:Row|None=None):
    """E is a prefix of F(Q), so checking F(Q) <= Q suffices."""
    if q<=p or q[:u-1]!=p[:u-1] or q[u-1][:r-1]!=p[u-1][:r-1]:
        return
    z=plug(p,q,u,r)
    if ceiling is not None:
        if (ceiling[:u]!=z[:u] or len(ceiling)!=len(z)
                or not covers(z,ceiling,range(1,len(z)+1))):
            return
        z=ceiling
    if check is not None:
        validate(z)
    right=list(walk(q,u,r,steps=steps,width=width,check=check))
    for f,left in walk(z,u,r,steps=steps,width=width,check=check):
        for t,path in reversed(right):
            if same_cycle(f,t,u,r):
                return Match('equal' if f==t else 'unroll',left,path)
        t,path=right[-1]
        if exact(f,t,check=check is not None):
            return Match('descent',left,path)


def terminal(p:Row,a:Skip|None=None,*,steps=48,width=128,
             depth=1,check:int|None=None):
    """Search finite equirank certificates. None means no certificate found."""
    if a is None or check is not None:
        validate(p)
        if not p or not standard(p[:-1]):
            raise ValueError("expected a standard proper prefix")
        found=skip(p,len(p))
        if a is not None and a!=found:
            raise ValueError("inconsistent skip")
        a=found
    if not a or a.x!=len(p) or a.level(p)!='tight':
        return
    if p[-1][0]==a.b:
        return Return('direct',simple(p,a,check=check))
    u,r=a.u,a.r
    ways=list(projections(p,a,check=check))
    seen=set()
    def test(base,q,path):
        if q in seen or q<=p:
            return
        seen.add(q)
        hit=upper(p,q,u,r,steps=steps,width=width,check=check)
        if hit:
            return Return(base.kind if not path else base.kind+'-fold',q,base,path,hit)

    for op in ways:
        if val:=test(op,op.result,()):
            return val
    for op in ways:
        q=op.result
        for t,path in walk(q,u,r,steps=steps,width=width,check=check):
            if path and (val:=test(op,t,path)):
                return val
    if depth:
        for op in ways:
            q=op.result
            if len(q)>=len(p) or not standard(q[:-1]):
                continue
            a1=skip(q,len(q))
            if not a1 or a1.level(q)!='tight' or a1.u<u or a1.u==u and a1.r<r:
                continue
            inner=terminal(q,a1,steps=steps,width=width,depth=depth-1,check=check)
            if inner:
                if val:=test(op,inner.result,(Edge('inner-'+inner.kind,q,inner.result),)):
                    return val


def higher_context(p:Row,a:Skip,*,steps=96,width=160,check:int|None=None):
    """Allow a suffix to reference u in row r+1 via an auxiliary root.

    The external address d in the discarded segment is replaced by the
    actual r-th parent of u. The retained tail has no external references.
    """
    from marked_block import sealed
    x,b,r,u=a.x,a.b,a.r,a.u
    if (a.level(p)!='tight' or u<2 or r>=len(p[0])
            or not sealed(p,u,x,r+1) or sealed(p,u,x,r)):
        return
    d=p[u-1][r-1]
    if not d or any(p[u-1][r:]):
        return
    if any(0<y<u for col in p[u:b-1]+(a.high,) for y in col):
        return
    if any(0<y<u and (y!=d or j>r) for col in p[b-1:x]
           for j,y in enumerate(col,1)):
        return
    h=len(p[0])
    def model(z):
        return ((0,)*h,(1,)*r+(0,)*(h-r))+tuple(
            tuple(y+2-u if y>=u else int(y>0) for y in col) for col in z[u:])
    short=p[:b-1]+(a.high,)
    t,q=model(p[:x]),model(short)
    try:
        validate(t)
        validate(q)
    except ValueError:
        return
    match=upper(t,q,2,r,steps=steps,width=width,check=check)
    if not match:
        return
    result=short+relative(p[x:],x+1,b+1)
    if check is not None:
        assert covers(short,p[:x],(*range(1,b),x))
        validate(result)
    return Return('higher-context',result,upper=match)


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int,default=1)
    args=cli.parse_args()
    p=parse(' '.join(args.columns))
    result=terminal(p,check=args.check)
    if result:
        print(result.kind,matrix_text(result.result))
        if result.upper:
            for side,path in [('lower',result.path),('F(Q)',result.upper.left),
                              ('Q',result.upper.right)]:
                for edge in path:
                    print(side,edge.kind,matrix_text(edge.after))
            print('join',result.upper.tag)
    else:
        print('no terminal certificate')
