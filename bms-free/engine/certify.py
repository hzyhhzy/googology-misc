"""Partial normalizer for arbitrary finite height. An unproved answer is UNKNOWN."""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from functools import lru_cache
from parents import Row, control, fmt, parse, standard, validate, diagonal
from partial import Solver, pad
from periodic import Frame, witness
from surgery import variants, apply_moves, expose, interval_reductions
import flex
import layers
import families
import segments
import bands
import epsilon
import epsilon_omega
import second_block
import rootcore as core
import replay
from words import length


@dataclass(frozen=True)
class Proof:
    left: tuple
    right: tuple
    kind: str
    frame: Frame | None

    def check(self, a: Row, b: Row) -> bool:
        x,y = apply_moves(a,self.left),apply_moves(b,self.right)
        if self.kind=='equal':
            return x==y
        if self.kind=='ordinary':
            return self.frame.check(x,y)
        return self.kind=='delayed' and flex.check(x,y,self.frame)


@lru_cache(65536)
def direct(a: Row,b: Row):
    if a==b:
        return 'equal',None
    if not a or not b or not control(a[-1]) or not control(b[-1]):
        return None
    f=witness(a,b)
    if f is not None:
        return 'ordinary',f
    f=flex.witness(a,b)
    if f is not None:
        return 'delayed',f
    return None


@lru_cache(8192)
def ready(a: Row,depth: int):
    return variants(a,depth)


def route(a: Row,b: Row,depth=1):
    lhs,rhs=ready(a,depth),ready(b,depth)
    for x,p in lhs.items():
        if x in rhs:
            return Proof(p,rhs[x],'equal',None)
    for x,p in lhs.items():
        for y,q in rhs.items():
            proof=direct(x,y)
            if proof:
                return Proof(p,q,*proof)
    return None


def certify(a: Row,b: Row,depth=1):
    """Find both comparison certificates. No candidate generation here."""
    validate(a)
    validate(b)
    if not standard(b):
        return None
    for d in range(depth+1):
        f=route(a,b,d)
        if f:
            g=route(b,a,d)
            if g:
                assert f.check(a,b) and g.check(b,a)
                return f,g
    return None


def candidates(a: Row):
    """Small targets only. Completeness is never inferred from these choices."""
    h,g=len(a[0]),max(map(control,a))
    z=pad(diagonal(g,2),h)
    if len(a)>=3:
        promoted=z+a[2:]
        if promoted!=a and standard(promoted):
            yield promoted
    for r in sorted(range(1,g+1),key=lambda x:abs(x-control(a[-1]))):
        for j in range(r,-1,-1):
            yield z+((2,)*j+(1,)*(r-j)+(0,)*(h-r),)


class Normalizer(Solver):
    def __init__(self, *, depth=1, search_width=4, blocks=True, compose=True, intervals=True, powers=True, eps=True, roots=True, second=True):
        self.depth=depth
        self.search_width=search_width
        self.blocks=blocks
        self.intervals=intervals
        self.powers=powers
        self.eps=eps
        self.roots=roots
        self.second=second
        self.contractions={}
        self.compose=blocks and compose
        self._pieces=lru_cache(2048)(self._parse)
        self.certificates={}
        super().__init__(extra=self._extra)

    def _parse(self,row: Row):
        return segments.decompose(row,self.scalar,self.colour)

    def _part_word(self,row: Row):
        if row and core.split(row).name=='limit':
            x=self.scalar(row)
            if x is not None:
                return core.palette(row,x)
            return None
        return self.colour(row)

    def word(self,row: Row):
        """Unlike the internal colour cache this can use the final scalar."""
        validate(row)
        return self._part_word(row) if self.roots else self.colour(row)

    def _colour(self,row: Row):
        if self.compose and row and max(map(control,row))<=2:
            w=segments.colour_two(row)
            self.colour_reasons[row]='colour-scan'
            return w
        if self.powers and row and len(row[0])>=3 and any(c[-1] for c in row):
            w=bands.colours(row,self.colour)
            if w is not None:
                self.colour_reasons[row]='bands'
                return w
        if self.eps and row and len(row[0])>=3 and any(c[-1] for c in row):
            w=epsilon.colours(row,self.colour)
            if w is not None:
                self.colour_reasons[row]='epsilon-reduction'
                return w
        if self.second and row and len(row[0])==3 and any(c[-1] for c in row):
            w=second_block.colours(row)
            if w is not None:
                self.colour_reasons[row]='second-block'
                return w
        if self.compose and row:
            r=self._pieces(row)
            if r:
                plan,labels,name=r
                job=segments.Computation(plan,len(row[0]),labels,verify=self.verify)
                w=job.word()
                if self.verify:
                    assert set(w.counts)=={-i for i,c in enumerate(row,1) if not c[0]}
                    assert length(w)==job.scalar()
                self.colour_reasons[row]=name
                return w
        if self.roots and row and len(row[0])>=3:
            r=core.split(row)
            if r.name!='limit':
                w=core.combine(row,r,self._part_word)
                if w is not None:
                    self.colour_reasons[row]='core-'+r.name
                    return w
                w=replay.combine(row,self._part_word,lambda x: None)
                if w is not None:
                    self.colour_reasons[row]='replay'
                    return w
        return super()._colour(row)

    def _extra(self,solver,a: Row):
        if self.powers and len(a[0])>=3 and any(c[-1] for c in a):
            v=bands.compare(a)
            if not v:
                return bands.boundary(len(a[0])),'power-boundary'
            if v<0:
                w=self.colour(a)
                if w is not None:
                    return length(w),'power-reduction'
        if self.eps and len(a[0])>=3 and any(c[-1] for c in a):
            if not epsilon.large(a):
                w=self.colour(a)
                if w is not None:
                    return length(w),'epsilon-reduction'
            elif not epsilon.compare(a):
                return epsilon.boundary(len(a[0])),'epsilon-boundary'
            elif self.roots:
                side=epsilon_omega.compare(a)
                if side==0:
                    return epsilon_omega.boundary(len(a[0])),'epsilon-omega-boundary'
                if side<0:
                    w=epsilon_omega.colours(a,self._part_word)
                    if w is not None:
                        return length(w),'epsilon-omega-reduction'
        if self.second and len(a[0])==3 and any(c[2] for c in a):
            side=second_block.compare(a)
            if side==0:
                return second_block.B,'second-block-boundary'
            if side<0:
                return second_block.shadow(a),'second-block-reduction'
        if self.blocks:
            p=layers.partition(a)
            if p is not None:
                return layers.quick(p,len(a[0])),'weighted'
        z=families.identify(a)
        if z:
            return z
        if self.intervals:
            for i,j,t in interval_reductions(a):
                z=self.scalar(t)
                if z is not None:
                    self.contractions[a]=(i,j,t)
                    return z,'contract-interval'
        if self.compose:
            r=self._pieces(a)
            if r:
                plan,_,name=r
                return segments.Computation(plan,len(a[0]),verify=self.verify).scalar(),name
        for i in range(1,len(a)-2):
            b=expose(a,i)
            if b is not None and standard(b):
                return b,'expose'
        return None

    def _scalar(self,a: Row):
        ans=super()._scalar(a)
        if ans is not None:
            return ans
        if not control(a[-1]):
            b=self.scalar(a[:-1])
            if b is not None:
                self.reasons[a]='successor'
                return b+a[-1:]
        if len(a)<=self.search_width and self.depth>=0 and control(a[-1]):
            for t in candidates(a):
                pair=certify(a,t,self.depth)
                if pair:
                    self.certificates[a]=pair
                    self.reasons[a]='two certificates'
                    return t
        return None


def normalize(row: Row, **kw):
    return Normalizer(**kw).normalize(row)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('columns',nargs='+',help='one absolute parent column per argument')
    parser.add_argument('--depth',type=int,default=1)
    parser.add_argument('--search-width',type=int,default=4)
    parser.add_argument('--show',action='store_true')
    parser.add_argument('--target',help='check only this proposed standard form')
    args=parser.parse_args()
    a=parse(' '.join(args.columns))
    if args.target:
        b=parse(args.target)
        pair=certify(a,b,args.depth)
        print(fmt(b) if pair else 'UNKNOWN')
        if pair:
            print(*pair,sep='\n')
    else:
        engine=Normalizer(depth=args.depth,search_width=args.search_width)
        b=engine.normalize(a)
        print(fmt(b) if b is not None else 'UNKNOWN')
        if args.show:
            print(engine.reasons[a])
            if a in engine.certificates:
                print(*engine.certificates[a],sep='\n')
