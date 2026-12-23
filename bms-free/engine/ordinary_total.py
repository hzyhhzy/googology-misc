"""Terminating normalization for ordinary BM4. Inputs here are parent tables.

See ordinary-total.zh-CN.md.  The reference version uses a single preliminary
separation and never adds another protective column.  Flags can enable finite
speedups, a step-by-step check, or the reference version by itself.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, depths, matrix_text as fmt, lower, natural, standard
from ordinary_order import canonical, ends, violations
from ordinary_general import initialize, step, Move
from ordinary_separate import prepare
from ordinary_sparse import incoming, prepare_sparse, move_marks, pairs_ok


def boundary(p:Row,y:int,v:int):
    """End the prefix at y, dropping its external tail relative to v or using T."""
    c=p[y-1]
    r=next((i for i,u in enumerate(c) if 0<u<v),None)
    if r is None:return lower(p[:y])
    return p[:y-1]+(c[:r]+(0,)*(len(c)-r),)


def local(p:Row,v:int):
    return not any(u>=v for _,u,_ in violations(p,check=False))


def width_bound(p:Row,*,sparse=False):
    """Input-sensitive bound from the original paths after one preparation."""
    initialize(p)
    if not p:return 0
    if standard(p):return len(p)
    height=[0]
    total=0
    for col in (prepare_sparse(p)[0] if sparse else prepare(p)):
        depth=height[col[0]]+1
        height.append(depth)
        total+=1<<max(0,depth-2)
    return total


def width_exponent(h:int,n:int) -> int:
    """Uniform width bound is 2**this, for n>0. Do not allocate it."""
    if h<1 or n<1:raise ValueError("expected positive dimensions")
    return min(n*(n-1)//2,(n-1)*max(1,h-1))


def fits_width(n:int,exponent:int) -> bool:
    """Compare with a power of two without ever constructing that integer."""
    return n<=1 or (n-1).bit_length()<=exponent


class Words:
    """Keep the omitted ancestry at a terminal that has changed its parent."""
    def __init__(self,p:Row):
        self.origin=[()]
        self.bound=0
        for i,c in enumerate(p,1):
            path=self.origin[c[0]]+(i,)
            self.origin.append(path)
            self.bound+=1<<max(0,len(path)-2)
        self.words=self.origin

    def after(self,z:Move):
        assert z.separation is None
        a,v,x,t=z.a,z.v,z.x,self.words
        if z.s==1:self.words=t[:a]+t[v:]
        else:
            clone=[t[a]+y[len(t[v]):] for y in t[v+1:x+1]]
            self.words=t[:a+1]+clone+t[z.start:]
        self.check(z.result)

    def check(self,p:Row):
        t=self.words
        assert len(t)==len(p)+1 and len(set(t))==len(t)
        assert len(p)<=self.bound
        end=ends(p)
        masks=[]
        for i,c in enumerate(p,1):
            u=c[0]
            word=t[i]
            assert word[:len(t[u])]==t[u] and len(word)>len(t[u])
            path=self.origin[word[-1]]
            assert word==tuple(x for x in path if x in word) and word[0]==path[0]
            if end[i]>i:assert len(word)==1+len(t[u])
            mask=sum(1<<k for k in word)
            assert all(mask & old != mask for old in masks)
            masks.append(mask)
        return True


class Invariant(NamedTuple):
    tags:tuple[int,...]
    limits:tuple[int,...]
    frozen:tuple[int,...]

    @classmethod
    def initial(cls,p:Row):
        n=len(p)
        tag=tuple(range(1,n+1))
        return cls(tag,incoming(p),tag)

    def check(self,p:Row,marks=None):
        tag,limit,frozen=self
        if marks is not None:assert pairs_ok(p,limit,frozen,marks)
        n=len(p)
        assert len(tag)==len(limit)==len(frozen)==n
        assert natural(depths(p))==p
        last=ends(p)
        for i,(t,e,f) in enumerate(zip(*self),1):
            u=p[i-1][0]
            if u:assert tag[u-1]<t
            assert i<=f<=last[i] and (f==n or p[f][0]<=i)
            assert not any(i in c[e:] for c in p[f:]),("edge",i,e,f)
            if f>i:
                assert local(p[:f-1],i),("prefix",i,e,f)
                assert local(boundary(p,f,i),i),("boundary",i,e,f)
            r=marks[i-1] if marks else e-1
            if r>1:
                assert u and p[i-1][:r]==(u,)*r
                for v in range(i+1,last[i]+1):
                    for j,z in enumerate(p[v-1],1):
                        if z!=u:continue
                        terminal=v==last[i] and j==control(p[v-1])
                        inside=v==f and p[v-1][j:]<=p[i-1][j:]
                        assert terminal or inside,("protection",i,e,f,v,j)
        return True

    def after(self,op:Move):
        tags,levels,frozen=self
        assert not op.separation
        x,a,v,s=op.x,op.a,op.v,op.s
        start=op.start
        front=len(op.q)
        keep=a if s>=2 else a-1
        if s>=2:
            assert s>=levels[a-1] and start>frozen[a-1]
        off=front+1-start
        tag=tags[:keep]+(tags[v:x] if s>=2 else ())+tags[start-1:]
        limit=levels[:keep]+(2,)*(front-keep)+levels[start-1:]
        last=ends(op.result)
        new=[]
        for i in range(1,keep+1):
            f=frozen[i-1]
            if s>=2 and i==a:f=front
            elif f>keep:
                if f>=x:
                    assert f==x and (s==1 or not op.active)
                    f=x+off
                else:
                    assert s==1 and f<v
                    f=keep
            new.append(f)
        new.extend(last[keep+1:front+1])
        new.extend(y+off for y in frozen[start-1:])
        return Invariant(tag,limit,tuple(new))


def fixed_step(p:Row,*,jump=False):
    """Select a move and whether it uses the reference column."""
    if jump:
        z=step(p)
        if not z:return None,False
        if z.s==1:return z,False
        if not z.separation:
            if z.v==z.x or local(boundary(z.q,len(z.q),z.a),z.a):
                return z,False
    return step(p,fixed=True),True


def prepared_route(p:Row,*,jump=False,check=False,k=1,labels=False,limit=None,marks=None):
    """The input must have passed through prepare. Yield (move, reference)."""
    inv=None
    if check or labels:
        words=Words(p)
        inv=Invariant.initial(p)
        assert inv.check(p,marks)
    i=0
    while True:
        z,reference=fixed_step(p,jump=jump)
        if not z:return
        if limit is not None and i>=limit:
            raise RuntimeError(f"rewrite budget {limit} exceeded")
        if check:assert z.check(p,k,fixed=reference)
        if inv is not None:
            words.after(z)
            inv=inv.after(z)
            if marks is not None:marks=move_marks(marks,z)
            assert inv.check(z.result,marks)
        yield z,reference
        p=z.result
        i+=1


def describe(z,phase):
    return (phase,z.kind,"x",z.x,"a",z.a,"s",z.s,"v",z.v,
            "guard" if z.separation else "active" if z.active else "closed",
            "->",fmt(depths(z.result)))


def normalize(p:Row,*,quick=None,jump=True,trace=False,check=False,k=1,
              labels=False,limit=None,sparse=False):
    """Return an equal-rank standard ordinary table, still as parent addresses.

    By default the strictly increasing fast pass is guarded by the width
    theorem. If it would exceed the bound, restart with the original input.
    quick=0 skips the optional fast pass. With jump=False
    the following pass uses only the column of the reference proof.  The
    optional explicit 'limit' raises an error rather than returning a guess.
    """
    initialize(p)
    if not p or standard(p):return p
    if (quick is not None and quick<0) or (limit is not None and limit<0):
        raise ValueError("negative budget")
    original=p
    exponent=width_exponent(len(p[0]),len(p))
    n=0
    while quick is None or n<quick:
        z=step(p)
        if z is None:return p
        if limit is not None and n>=limit:
            raise RuntimeError(f"rewrite budget {limit} exceeded")
        if not fits_width(len(z.result),exponent):
            p=original
            sparse=True
            if trace:print("restart from input ->",fmt(depths(p)))
            break
        if check:assert z.check(p,k)
        p=z.result
        if trace:print(*describe(z,"fast"))
        n+=1
    if standard(p):return p
    if sparse:p,marks=prepare_sparse(p,verify=check,k=k)
    else:p,marks=prepare(p,verify=check,k=k),None
    if trace:print("prepare ->",fmt(depths(p)))
    for z,reference in prepared_route(p,jump=jump,check=check,k=k,labels=labels,marks=marks,
                                     limit=None if limit is None else limit-n):
        p=z.result
        if trace:print(*describe(z,"reference" if reference else "jump"))
    return p
