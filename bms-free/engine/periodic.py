"""Exact decision of cofinal same-row ancestor coverage of basic sequences."""
from __future__ import annotations
from dataclasses import dataclass
from functools import lru_cache
from parents import Row, chain, control, expand, covers, validate


@dataclass(frozen=True)
class Pattern:
    start: int
    step: int
    height: int
    active: int
    spine: tuple[frozenset[int],...]


@lru_cache(32768)
def pattern(b: Row) -> Pattern:
    r=control(b[-1])
    if not r:
        raise ValueError("a genuine limit column is required")
    v=b[-1][r-1]
    h=len(b[0])
    tracks=tuple(frozenset(p for p in chain(b,len(b),j) if p>=v)
                 if j<r-1 else frozenset() for j in range(h))
    return Pattern(v,len(b)-v,h,r,tracks)


@dataclass(frozen=True)
class Frame:
    prefix: tuple[int,...]
    block: tuple[int,...]
    gap: int

    def positions(self,k: int):
        return self.prefix+tuple(i+b*self.gap for b in range(k+1) for i in self.block)

    def index(self,target: Row,k: int):
        y=pattern(target)
        return (self.block[-1]+k*self.gap-y.start)//y.step

    def check(self,a: Row,b: Row) -> bool:
        x,y=pattern(a),pattern(b)
        if x.height!=y.height or len(self.prefix)+1!=x.start or len(self.block)!=x.step:
            return False
        if self.block[0]<y.start or self.gap%y.step!=0:
            return False
        if self.gap<=self.block[-1]-self.block[0]:
            return False
        p=(0,)+self.prefix+self.block
        if not covers(a[:-1],expand(b,self.index(b,0)),p[1:]):
            return False
        for t,j in requirements(a):
            k=p[t]
            if k>=y.start and y.start+(k-y.start)%y.step not in y.spine[j]:
                return False
        return True


@lru_cache(32768)
def requirements(a: Row):
    """(source position,row) needed as an ancestor arbitrarily far to the right."""
    x=pattern(a)
    terms={(a[-1][j],j) for j in range(x.active-1)}
    terms.update((v,j) for c in a[x.start-1:-1] for j,v in enumerate(c)
                  if 0<v<x.start)
    return tuple(sorted(terms))


@lru_cache(4096)
def target_columns(b: Row, blocks: int):
    q=expand(b,blocks-1)
    return tuple(tuple(frozenset(chain(q,i,j)) for j in range(len(c)))
                 for i,c in enumerate(q,1))


def witness(a: Row,b: Row,*,nodes=None) -> Frame | None:
    """Exact for limits unless the caller requests a bounded search."""
    x,y=pattern(a),pattern(b)
    if x.height!=y.height or x.active>y.active:
        return None
    n=len(a)-1
    need=[[] for _ in range(n+1)]
    for v,j in requirements(a):
        need[v].append(j)
    allowed=[set(range(y.start,y.start+y.step))]
    for i in range(1,n+1):
        ok=allowed[0].intersection(*(y.spine[j] for j in need[i]))
        if i>=x.start and not ok:
            return None
        allowed.append(ok)
    q=target_columns(b,n)
    chosen=[0]

    def visit(i):
        nonlocal nodes
        if i>n:
            left=tuple(chosen[1:x.start])
            block=tuple(chosen[x.start:])
            gap=((block[-1]-block[0])//y.step+1)*y.step
            return Frame(left,block,gap)
        lo=max(chosen[-1]+1,y.start if i>=x.start else 1)
        # Skip no whole unused target blocks. After the last selection try
        # its remaining suffix and the whole next block, if any.
        last=chosen[-1]
        hi=(y.start+y.step-1 if last<y.start else
            y.start+((last-y.start)//y.step+2)*y.step-1)
        hi=min(hi,len(q)-(n-i))
        for k in range(lo,hi+1):
            if nodes is not None:
                if nodes<=0:
                    return None
                nodes-=1
            if k>=y.start and y.start+(k-y.start)%y.step not in allowed[i]:
                continue
            if all(not v or chosen[v] in q[k-1][j] for j,v in enumerate(a[i-1])):
                chosen.append(k)
                r=visit(i+1)
                if r is not None:
                    return r
                chosen.pop()
        return None
    return visit(1)


def le(a: Row,b: Row) -> bool:
    return witness(a,b) is not None


def equivalent(a: Row,b: Row) -> bool:
    return control(a[-1])==control(b[-1]) and le(a,b) and le(b,a)
