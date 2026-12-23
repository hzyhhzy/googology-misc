"""The least marked ancestor extension and elementary unrestricted lower bounds."""
from __future__ import annotations
from free_bms import Row,validate,marked


def ancestor(p: Row,i: int,r: int,target: int):
    """r is zero-based; zero carries no constraint."""
    while i>target:
        i=p[i-1][r]
    return i==target


def contained(p: Row,q: Row):
    return len(q)>=len(p) and all(not t or ancestor(q,i,r,t)
                                for i,c in enumerate(p,1) for r,t in enumerate(c))


def closure(p: Row) -> Row:
    """The smallest marked extension in row-ancestor order, with fixed addresses."""
    h=validate(p)
    a=[list(c) for c in p]
    for r in range(h-2,-1,-1):
        need=[{t for t in (c[r],c[r+1]) if t} for c in a]
        for j in range(len(p)-1,0,-1):
            if need[j]:
                a[j][r]=v=max(need[j])
                need[v-1].update(need[j]-{v})
    q=tuple(map(tuple,a))
    assert marked(q) and contained(p,q)
    return q


def lower(p: Row):
    """Drop one positive slot; prioritise an edge violating a local chain."""
    items=[]
    for j,c in enumerate(p):
        for r,x in enumerate(c):
            if x:
                defect=r>0 and not ancestor(p,j+1,r-1,x)
                items.append((not defect,j,r))
    for _,j,r in sorted(items):
        c=p[j]
        yield p[:j]+(c[:r]+(0,)+c[r+1:],)+p[j+1:],j+1,r+1


def safe(p: Row,a: int):
    """Targets v that can be skipped on the penultimate row down to a.

    Each current candidate v must keep its pointer inside the set under
    every possible seam inherited via the final row.
    """
    if not 1<=a<=len(p) or len(p[0])<2:
        raise ValueError("requires a positive anchor and at least two rows")
    s=set(range(a,len(p)+1))
    while True:
        reject=set()
        for i,c in enumerate(p,1):
            if c[-2] not in s:
                j=i
                while j>a:
                    reject.add(j)
                    j=p[j-1][-1]
        if not (reject&s):
            return s
        s-=reject


def relaxation(p: Row,q: Row):
    """Sufficient for rank(p)<=rank(q), also when q fails the marked test."""
    if len(p)!=len(q) or not p or len(p[0])<2:
        return False
    for a,b in zip(p,q):
        if a[:-2]!=b[:-2] or a[-1]!=b[-1]:
            return False
        if a[-2] and a[-2]!=b[-2] and b[-2] not in safe(q,a[-2]):
            return False
    return True


def promote(p: Row) -> Row:
    """Temporarily erase one low edge, refill it at a later safe target."""
    if not p or len(p[0])!=2:
        return p
    from free_fill import Fill,Before
    while True:
        for i,(a,b) in enumerate(p,1):
            choices=[]
            if b and b<i-1:
                choices.append(Before(i-1))
            if b:
                choices.append(Fill(b,i,2))
            for w in choices:
                j=w.start
                f,g=p[j-1]
                if not f or f>=j-1:
                    continue
                short=p[:j-1]+((0,g),)+p[j:]
                z=w.find(short)
                if z<=f:
                    continue
                q=w.apply(short)
                if relaxation(p,q):
                    break
            else:
                continue
            p=q
            break
        else:
            return p


def shorten(p: Row):
    """All direct one-edge penultimate shortcuts allowed by safe()."""
    if len(p[0])<2:
        return
    for a in range(1,len(p)-1):
        ok=safe(p,a)
        for j,c in enumerate(p):
            if c[-2]>a and c[-2] in ok:
                yield p[:j]+(c[:-2]+(a,c[-1]),)+p[j+1:],j+1,a


def raise_one(p: Row):
    if len(p[0])<2:
        return
    for j,c in enumerate(p):
        for b in range(c[-2]+1,j+1):
            q=p[:j]+(c[:-2]+(b,c[-1]),)+p[j+1:]
            if not c[-2] or b in safe(q,c[-2]):
                yield q,j+1,b


def shorten_top(p: Row):
    """Move a top-row parent up its own chain. lower() already covers zero."""
    for j,c in enumerate(p):
        t=c[-1]
        while t:
            t=p[t-1][-1]
            if t:
                yield p[:j]+(c[:-1]+(t,),)+p[j+1:],j+1,t


def raise_top(p: Row):
    """All inverse top-row shortcuts, including an initially empty cell."""
    for j,c in enumerate(p):
        for b in range(c[-1]+1,j+1):
            if not c[-1] or ancestor(p,b,-1,c[-1]):
                yield p[:j]+(c[:-1]+(b,),)+p[j+1:],j+1,b


lower_moves=((lower,'drop'),(shorten,'short'),(shorten_top,'short-top'))
