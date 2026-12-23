"""Remove one lowered head after an arbitrary gap, via a tall descendant.

One-sided comparisons. In a projection, a separate cover supplies the other
direction. No standardness hypothesis. Absolute parent positions.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, chain, covers, depths, expand, natural, validate
from ordinary_order import ends
from ordinary_repeat import same, repeat, add_before
from ordinary_siblings import reaches
from ordinary_gap import erase_gap
from surgery import split_at
from interior import descend


def delete(p: Row,a: int,b: int):
    return p[:b-1]+tuple(tuple(a if y==b else y-int(y>b) for y in c) for c in p[b:])


def tall(p: Row,b: int,t:int):
    """A column strictly before the last one with b on row t+1."""
    return next((i for i in range(b+1,len(p)) if b in chain(p,i,t)),None)


def just_one(p: Row,a: int,b: int,t: int,k: int):
    """Proof when the last cut lies to the right of b."""
    assert p[-1][control(p[-1])-1]>b
    z=tall(p,b,t)
    assert z and ends(p)[b+1]==len(p)
    assert not any(a<=y<b for c in p[b:] for y in c)
    q=delete(p,a,b)
    g=p[:b-1]+(same(a,t+1,len(p[0])),)
    l=max(k,1)
    r=expand(q,l)
    assert covers(g,r,tuple(range(1,b))+(z-1,))
    if control(q[-1])==1 and q[-1][0]==b:
        double=expand(q,2*l+1)
    else:
        double=repeat(expand(q,l+1),b,len(r))
    length=len(r)-b+1
    assert double[:len(r)+length]==r+tuple(tuple(y+length if y>=b else y for y in c)
                                           for c in r[b-1:])
    # Replace the second copy by the gate. Its descent after adding the
    # first copy uses the fixed-prefix transport lemma.
    merged=r+g[-1:]
    upper=expand(merged,1)
    small=expand(p,l)
    im=tuple(range(1,b))+(len(r)+1,)+tuple(range(len(r)+b-a+1,len(upper)+1))
    assert covers(small,upper,im),(small,upper,im)
    return q


class Head(NamedTuple):
    a:int
    b:int
    t:int
    result:Row
    branch:str

    def verify(self,p: Row,k=2):
        a,b,t,q,branch=self
        if branch=='high':
            assert erase_gap(p,a,b)==q
        elif branch=='inside':
            assert just_one(p,a,b,t,k)==q
        else:
            m=control(p[-1])
            u=p[-1][m-1]
            step=len(p)-u
            pos=b+1+(k+1)*step
            w=expand(p,k+1)
            # End the extra copy with its tall witness only.
            z=tall(p,b,t)
            assert z
            v=b+(k+1)*step
            w=w[:pos-1]+(same(v,t+1,len(p[0])),)
            assert w[:len(expand(p,k))]==expand(p,k)
            assert covers(w,expand(p,k+1),tuple(range(1,pos))+(v+z-b,))
            w=erase_gap(w,a+(k+1)*step,v)
            assert w
            for i in range(k,-1,-1):
                w=just_one(w,a+i*step,b+i*step,t,1)
            z=expand(q,k+1)
            witness=tall(p,b,t)-1+(k+1)*(len(q)-u)
            assert covers(w,z,tuple(range(1,len(w)))+(witness,))
        return True


def head(p: Row,a: int,b: int):
    if not 1<=a<b<len(p)-1:
        return None
    t=p[b-1].count(a)
    if not t or t>=len(p[0]) or p[b-1]!=(a,)*t+p[a-1][t:]:
        return None
    if not tall(p,b,t) or ends(p)[b+1]!=len(p):
        return None
    m=control(p[-1])
    if not m:
        return None
    u=p[-1][m-1]
    if u==a:
        if m>t+1 or p[-1].count(a)!=1 or any(a<=y<b for y in p[-1][:m-1]):
            return None
    elif a<=u<b or u==b and m<=t:
        return None
    if any(a<=y<b for c in p[b:-1] for y in c):
        return None
    if u!=a and any(a<=y<b for y in p[-1]):
        return None
    q=delete(p,a,b)
    if natural(depths(q))!=q:
        return None
    branch='high' if u==b else 'inside' if u>b else 'outer'
    return Head(a,b,t,q,branch)


def raised_core(p: Row,q: Row,a:int,j:int):
    """Split at the first different row, and restore the former parents."""
    old,new=p[a-1],q[a-1]
    if new<=old or new[:j]!=old[:j]:
        return None
    keep=next(r for r in range(j,len(old)) if new[r]!=old[r])
    weak=split_at(q,a,j,retain=keep)
    if not weak:
        return None
    z=weak[:a-1]+(old,)+weak[a:]
    if weak!=z:
        try:validate(z)
        except ValueError:return None
        if not covers(weak,z,range(1,len(z)+1)):
            return None
    return z


class Project(NamedTuple):
    a:int
    end:int
    j:int
    result:Row
    proof:Head
    cut:bool

    def verify(self,p: Row,k=2):
        a,e,j,q,proof,cut=self
        z=raised_core(p,q,a,j)
        assert z and proof.verify(z,k)
        w=repeat(p,a+1,e)
        im=tuple(range(1,a+1))+(e,)+tuple(range(e+1,len(w)+1))
        assert covers(proof.result,w,im)
        if not cut:
            assert covers(p,q,tuple(range(1,a))+tuple(range(a+1,len(q)+1)))
        else:
            step=len(p)-a
            pos=tuple(range(1,a))+tuple(a+1+r*(step+1)+i
                                          for r in range(k+1) for i in range(step))
            assert covers(expand(p,k),expand(q,k),pos)
        return True


def projects(p: Row):
    n=len(p)
    if n<5 or not control(p[-1]):
        return
    for a in range(2,n-2):
        b=p[a-1]
        d=control(b)
        if not d or p[a][0]!=a or ends(p)[a+1]!=n:
            continue
        for e in range(a+1,n):
            x=p[e-1]
            j=sum(y>=a for y in x)
            if not 0<j<=d or x[j:]<=b[j:] or any(
                a not in chain(p,e,i) for i in range(j)):
                continue
            t=j+1
            if t>=len(b) or not tall(p,a,t):
                continue
            high=b[:j]+x[j:]
            stem=p[:a-1]+(high,(a,)*t+b[t:])
            m=control(p[-1])
            cut=p[-1][m-1]==a and m<=t
            q=stem+tuple(tuple(y+int(y>=a and not (cut and i==n and r==m))
                          for r,y in enumerate(c,1)) for i,c in enumerate(p[a:],a+1))
            if natural(depths(q))!=q:
                continue
            if not covers(p[:a],q[:a+1],tuple(range(1,a))+(a+1,)):
                continue
            z=raised_core(p,q,a,j)
            if not z or natural(depths(z))!=z:
                continue
            proof=head(z,a,a+2)
            if proof:
                yield Project(a,e,j,q,proof,cut)

class Front(NamedTuple):
    b:int
    e:int
    result:Row

    def verify(self,p: Row):
        b,e,q=self
        z=repeat(p,b,e)
        assert covers(q,z,tuple(range(1,b))+(e,)+tuple(range(e+1,len(z)+1)))
        assert covers(p,q,tuple(range(1,b))+tuple(range(b+1,len(q)+1)))
        return True


def fronts(p: Row):
    """Use a single high image from a repeated live prefix."""
    last=ends(p)
    seen=set()
    for b in range(2,len(p)-1):
        for e in range(b+1,last[b]):
            if control(p[e-1])<=1:
                continue
            anchor=b-1
            v=[]
            for j in range(len(p[0])):
                want=set(chain(p,e,j))
                while anchor and anchor not in want:
                    anchor=p[anchor-1][j] if j else anchor-1
                v.append(anchor)
            u=tuple(v)
            if u<=p[b-1] or u==p[b-2] or (b,u) in seen:
                continue
            seen.add((b,u))
            q=p[:b-1]+(u,)+tuple(tuple(y+int(y>=b) for y in c) for c in p[b-1:])
            if natural(depths(q))==q:
                yield Front(b,e,q)

class NextTree(NamedTuple):
    a:int
    t:int
    result:Row
    larger:Row
    proof:Head

    def verify(self,p: Row,k=2):
        a,t,q,w,proof=self
        z=split_at(q,a,t-1,retain=control(p[a-1]))
        assert z and proof.result==p and proof.verify(z,k)
        b=a+1
        assert reaches(q[:b+1],w[:b+1],verify=True)
        if p[-1][control(p[-1])-1]==a and control(p[-1])<=t:
            step=len(p)-a
            pos=tuple(range(1,a))+tuple(a+1+r*(step+1)+i
                                         for r in range(k+1) for i in range(step))
            assert covers(expand(p,k),expand(w,k),pos)
        else:
            assert covers(p,w,tuple(range(1,a))+tuple(range(a+1,len(w)+1)))
        return True


def next_trees(p: Row):
    """The first child witnesses the rise, its next sibling can recover it."""
    n=len(p)
    if n<5 or not control(p[-1]):
        return
    for a in range(2,n-2):
        x,c=p[a-1:a+1]
        d=control(x)
        t=c.count(a)+1
        if not (2<=t<=d<control(c) and c[:t-1]==(a,)*(t-1) and c[t-1:d]==x[t-1:d]):
            continue
        if p[a+1][0]!=a or ends(p)[a+2]!=n:
            continue
        m=control(p[-1])
        cut=p[-1][m-1]==a and m<=t
        b=a+1
        q=p[:a-1]+(x[:t-1]+c[t-1:],(a,)*t+x[t:])+tuple(
            tuple(b if y==a and not (cut and i==n and j==m) else y
                  for j,y in enumerate(col,1)) for i,col in enumerate(p[a+1:],a+2))
        if natural(depths(q))!=q:
            continue
        z=split_at(q,a,t-1,retain=d)
        if not z or natural(depths(z))!=z:
            continue
        proof=head(z,a,a+2)
        if not proof:
            continue
        addition=(b,)*(t-1)+c[t-1:]
        if not reaches(q[:b+1],q[:b]+(addition,)):
            continue
        w=q[:b]+(addition,)+tuple(tuple(y+int(y>b) for y in col) for col in q[b:])
        if natural(depths(w))==w:
            yield NextTree(a,t,q,w,proof)

class Context(NamedTuple):
    part:Project|NextTree
    result:Row

    def verify(self,p: Row,k=2):
        from ordinary_copies import relative
        item,q=self
        active=isinstance(item,Project)
        a=item.a
        end=len(item.result)-int(active)
        assert item.verify(p[:end],k)
        m=control(p[-1])
        if not m:
            assert q[:-1]==item.result+relative(p[end:-1],end+1,end+1+int(active))
            return True
        cut=p[-1][m-1]
        y=expand(p,k)
        for i in (range(k,-1,-1) if cut<=a else [0]):
            shift=i*(len(p)-cut)
            t=end+shift
            if active:
                z=next(w for w in projects(y[:t]) if w.a==a+shift and w.end==item.end+shift and w.j==item.j)
            else:
                z=next(w for w in next_trees(y[:t]) if w.a==a+shift and w.t==item.t)
            assert z.verify(y[:t],k)
            y=z.result+relative(y[t:],t+1,t+1+int(active))
        assert y==expand(q,k)
        return True


def contexts(p: Row,*,adjacent=False):
    from ordinary_copies import relative
    n=len(p)
    if n<6:return
    for end in range(n-1,4,-1):
        if p[end][0]>=end:
            continue
        for w in (next_trees if adjacent else projects)(p[:end]):
            t=w.t if adjacent else w.j+1
            if any(w.a<y<=end or y==w.a and r>t
                   for c in p[end:] for r,y in enumerate(c,1)):
                continue
            q=w.result+relative(p[end:],end+1,end+1+int(not adjacent))
            if natural(depths(q))==q:
                yield Context(w,q)
