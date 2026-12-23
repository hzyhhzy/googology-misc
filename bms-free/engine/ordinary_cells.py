"""Enumerate independent ranges of row multiplicities from uniform certificates."""
from __future__ import annotations
from typing import NamedTuple
from ordinary_stretch import stretch,compress
import ordinary_uniform as un
from parents import Row,control,natural,depths,standard,validate
from arithmetic import ordinal_sum,units


class Cell(NamedTuple):
    base:Row
    lengths:tuple[int,...]
    free:tuple[int,...]     # one row number per input run, 0 for equality
    certificate:un.Certificate | None

    def source(self):
        return stretch(self.base,self.lengths)

    def includes(self,sizes):
        return len(sizes)==len(self.lengths) and all(
            m>=d if f else m==d for m,d,f in zip(sizes,self.lengths,self.free))

    def vector(self,sizes):
        if not self.includes(sizes):raise ValueError('lengths outside cell')
        mult=[1]*sum(self.lengths)
        for m,d,i in zip(sizes,self.lengths,self.free):
            if i:mult[i-1]+=m-d
        return tuple(mult)

    def value(self,sizes):
        if self.certificate is None:return
        return stretch(self.certificate.result,self.vector(sizes))


def split(lengths,fixed,exact):
    """Separate the extendible coordinates from the newly fixed ones."""
    free=[]
    bad=[]
    i=1
    for j,t in enumerate(lengths):
        k=0
        if j not in exact:
            k=next((u for u in range(i,i+t) if u not in fixed),0)
            if not k:bad.append(j)
        free.append(k)
        i+=t
    return tuple(free),bad


def increase(lengths,j):
    return lengths[:j]+(lengths[j]+1,)+lengths[j+1:]


def basic_proof(p):
    return un.search(p) or un.search(p,nodes=48,depth=4)


def cells(base,proof=basic_proof,*,cap=5):
    """Disjoint cover, possibly with unresolved cells. The cap is a safety limit."""
    lengths=(1,)*len(base[0])

    def rec(sizes,exact):
        p=stretch(base,sizes)
        w=proof(p) if not cap or max(sizes)<=cap else None
        free,bad=split(sizes,w.fixed if w else (),exact)
        yield Cell(base,sizes,free,w)
        if w is None:return
        for j in bad:
            yield from rec(increase(sizes,j),exact)
            exact=exact | {j}
    yield from rec(lengths,frozenset())


def locate(p: Row,proof=basic_proof):
    """Follow just the branch for this particular input, with no search cap."""
    if not p:raise ValueError("empty input")
    base,target=compress(p)
    sizes=(1,)*len(target)
    exact=set()
    while True:
        q=stretch(base,sizes)
        w=proof(q)
        free,bad=split(sizes,w.fixed if w else (),exact)
        for j in bad:
            if target[j]>sizes[j]:
                sizes=increase(sizes,j)
                break
            exact.add(j)
        else:
            cell=Cell(base,sizes,free,w)
            assert cell.includes(target)
            return cell

class Piece(NamedTuple):
    source:Row
    cell:Cell
    runs:tuple[int,...]

    def padded(self,p):
        zeros=(0,)*(len(self.source[0])-sum(self.runs))
        return tuple(c+zeros for c in stretch(p,self.cell.vector(self.runs)))

    def path(self):
        if self.cell.certificate:
            for step in self.cell.certificate.steps:
                yield step.rule,self.padded(step.result)

    def result(self):
        if self.cell.certificate:
            return self.padded(self.cell.certificate.result)


def describe(p: Row,proof=basic_proof,*,check=True):
    """One applicable certificate per first-row tree, including its actual run sizes."""
    if check:
        validate(p)
        if natural(depths(p))!=p:
            raise ValueError('expected ordinary BM4 parent addresses')
    for tree in units(p):
        h=max(1,max(map(control,tree)))
        active=tuple(c[:h] for c in tree)
        cell=locate(active,proof)
        runs=compress(active)[1]
        item=Piece(tree,cell,runs)
        if check:
            assert item.padded(cell.source())==tree
            if cell.certificate:
                assert un.check(cell.source(),cell.certificate)
                assert standard(item.result())
        yield item


def normalize(p: Row,proof=basic_proof,*,check=True):
    """Normalize by stretches of proved cells. Return None if any cell is open."""
    parts=[]
    for piece in describe(p,proof,check=check):
        q=piece.result()
        if q is None:return None
        parts.append(q)
    q=ordinal_sum(parts)
    if check:
        assert standard(q) and natural(depths(q))==q
        assert p<=q and (p==q)==standard(p)
    return q
