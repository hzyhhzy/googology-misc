"""An ancestor simulation allowing delayed lowering of a target column."""
from __future__ import annotations
from functools import lru_cache
from parents import Row, control, chain, covers, expand, validate
from periodic import pattern, Frame


def incoming(a: Row):
    degree=[1]*(len(a)+1)
    for c in a:
        for j,t in enumerate(c,1):
            if t:
                degree[t]=max(degree[t],j)
    return degree


@lru_cache(65536)
def permitted(b: Row, w: int, d: int, required: tuple[int,...]) -> bool:
    """Match demanded ancestors after T steps of control row at least d.

    Use all possible stopping points on one row before moving up a row.
    States record the old vertex supplying the as yet unfixed suffix.
    """
    if not any(required):
        return True
    states={w}
    for j,target in enumerate(required):
        if not any(required[j:]):
            return True
        new=set()
        for u in states:
            found=[]
            v=u
            while v and v!=target:
                found.append(v)
                v=b[v-1][j]
            if v==target:
                if j+1>=d:
                    new.update(found)
                else:
                    new.add(u)
        if not new:
            return False
        states=new
    return True


def cover_at(a: Row, b: Row, positions, degrees=None, start=1):
    p=(0,)+tuple(positions)
    if (len(p)!=len(a)+1 or p[-1]>len(b) or any(i>=j for i,j in zip(p,p[1:]))):
        return False
    degrees=incoming(a) if degrees is None else degrees
    return all(permitted(b,p[i],degrees[i],tuple(p[t] for t in a[i-1]))
               for i in range(start,len(p)))


def finite(a: Row, b: Row):
    if len(a)>len(b):
        return None
    d=incoming(a)
    mapping=[0]
    def visit(i):
        if i>len(a):
            return tuple(mapping[1:])
        req=tuple(mapping[t] for t in a[i-1])
        for j in range(mapping[-1]+1,len(b)+1-(len(a)-i)):
            if permitted(b,j,d[i],req):
                mapping.append(j)
                m=visit(i+1)
                if m is not None:
                    return m
                mapping.pop()
        return None
    return visit(1)


def check(a: Row,b: Row,f: Frame) -> bool:
    x=pattern(a)
    y=pattern(b)
    if x.height!=y.height or len(f.prefix)+1!=x.start or len(f.block)!=x.step:
        return False
    if f.gap%y.step!=0 or f.gap<=f.block[-1]-f.block[0]:
        return False
    split=y.start+((f.block[0]-y.start)//y.step)*y.step
    if split<y.start or f.prefix and f.prefix[-1]>=split:
        return False
    p=expand(a,1)
    q=expand(b,f.index(b,1))
    return cover_at(p,q,f.positions(1),incoming(expand(a,2)))


def witness(a: Row,b: Row,budget=None,*,gaps=1,nodes=None):
    """Search for a sufficient periodic certificate. Failure is inconclusive."""
    x=pattern(a)
    y=pattern(b)
    if x.height!=y.height or (x.active>=2 and y.active<2):
        return None
    if budget is None:
        budget=len(a)-1
    n=len(a)-1
    z=expand(b,budget-1)
    if len(z)<n:
        return None
    deg=incoming(expand(a,2))
    chosen=[0]
    def visit(i):
        nonlocal nodes
        if i>n:
            block=tuple(chosen[x.start:])
            for j in range(1,gaps+1):
                gap=((block[-1]-block[0])//y.step+j)*y.step
                f=Frame(tuple(chosen[1:x.start]),block,gap)
                if check(a,b,f):
                    return f
            return None
        first=chosen[-1]+1
        if i==x.start:
            first=max(y.start,y.start+((first-y.start+y.step-1)//y.step)*y.step)
        req=tuple(chosen[t] for t in a[i-1])
        last=min(len(z)-(n-i),
                 max(y.start+y.step-1,y.start+((first-y.start)//y.step+2)*y.step-1))
        for k in range(first,last+1):
            if nodes is not None:
                if nodes<=0:
                    return None
                nodes-=1
            if permitted(z,k,deg[i],req):
                chosen.append(k)
                f=visit(i+1)
                if f:
                    return f
                chosen.pop()
        return None
    return visit(1)
