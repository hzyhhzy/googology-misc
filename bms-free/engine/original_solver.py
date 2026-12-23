"""Ordinary-domain rules before falling back to marked-parent theorems."""
from parents import Row, control, depths, natural
from certify import Normalizer
from partial import pad
from ordinary_blocks import scalar as chain_scalar
import decorated
import private_peaks as peaks
import ordinary_repeat as rep
from ordinary_four_all import classify
from ordinary_order import canonical, violations
from ordinary_siblings import erase
from ordinary_lift import lifts
import ordinary_bridge as bridge
import ordinary_promote as promo
import ordinary_shadow as shadow
import ordinary_four as mixed
import ordinary_closure as oc
import ordinary_gap as gap
import ordinary_return as ret
import ordinary_ahead as ahead
import ordinary_fold as fold
import ordinary_deep_fold as deep
import ordinary_trees as trees
import ordinary_copies as copies
import ordinary_heads as heads
import ordinary_spacer as spacer
import ordinary_fork as fork
import ordinary_gate as gate
import ordinary_rebase as rebase
import ordinary_cycle as cycle
import ordinary_outer as outer
import ordinary_endpoint as endpoint
import ordinary_pump as pump
import ordinary_shield as shield
import ordinary_anchor as anchor
import ordinary_ladder as ladder
import ordinary_paths as paths
import ordinary_forest as forest
import ordinary_cap as cap
from ordinary_chain import parse_chain
import ordinary_critical as critical


def fast(p: Row):
    """p is a known ordinary parent-address table with at least three active rows."""
    h=len(p[0])
    r=max(map(control,p))
    z=ret.recognize(p)
    if z:
        return z.result,'outer-return'
    x=mixed.leading_case(p)
    if x is not None:
        return x,'leading-peak'
    x=mixed.nested_case(p)
    if x is not None:
        return x,'nested-five'
    x=rep.identify(p)
    if x is not None:
        return x,'shared-peaks'
    if r==3:
        short=tuple(c[:3] for c in p)
        y=decorated.counted(short,verify=False)
        if y is not None:
            return pad(y,h),'three-row-scan'
    if r>3:
        x=chain_scalar(p,assume_ordinary=True)
        if x is not None:
            return x,'peak-chain'
        short=tuple(c[:r] for c in p)
        if peaks.compare(short,assume_ordinary=True)==0:
            return pad(peaks.bound(r),h),'two-peak-boundary'
    return None


class OriginalSolver(Normalizer):
    """Also run the new rules on every shorter ordinary problem."""
    def __init__(self,*,promotions=2,quick=True,**kw):
        self.promotions=promotions
        self.quick=quick
        self.paths={}
        self.extended={}
        self._next=None
        self._options=kw
        super().__init__(**kw)

    def _promote(self,p):
        if not self.promotions:
            return
        if self.quick:
            path=paths.search(p,start_wider=True,promotions=self.promotions,check=False)
            if not path and self.promotions>=2:
                path=paths.search(p,nodes=44,extended=True,promotions=self.promotions,check=False)
            if path:
                self.paths[p]=path
                return path[-1].result,path[0].rule
        if self.promotions>=2 and len(p)>=6:
            import ordinary_more
            proof=ordinary_more.search(p,include_short=False)
            if proof:
                self.extended[p]=proof
                return proof.result,proof.rule
        for q,label in self._wider(p):
            if canonical(q,check=False):
                return q,label
            if not self._next:
                self._next=OriginalSolver(promotions=self.promotions-1,quick=self.quick,**self._options)
            v=self._next.scalar(q)
            if v is not None:
                return v,label

    @staticmethod
    def _wider(p):
        for w in fold.folds(p):
            if len(w.result)==len(p) and w.result<p:
                yield w.result,'return-fold'
        z=copies.projected(p)
        if z and (len(z.result)>len(p) or len(z.result)==len(p) and z.result<p):
            yield z.result,'return-copies'
        for w in endpoint.endpoints(p):
            if len(w.result)==len(p) and w.result<p:
                yield w.result,'endpoint-return'
        for w,q in outer.windows(p,reverse=True):
            yield q,'double-return'
        for w in copies.contexts(p,grow=True):
            yield w.result,'return-before-suffix'
        for z in gate.gates(p):
            yield z.result,'shift-high-reference'
        for z in copies.direct(p):
            yield z.result,'high-return'
        for b in fork.forks(p):
            if len(b.result)>len(p):
                yield b.result,'late-branch'
        for b in gap.across(p):
            if len(b.result)>len(p):
                yield b.result,'interval-split'
        seen=set()
        for b in gap.seam_splits(p):
            seen.add(b.result)
            yield b.result,'split-before-seam'
        for b in heads.projects(p):
            seen.add(b.result)
            yield b.result,'projected-head'
        for b in heads.contexts(p):
            if b.result not in seen:
                seen.add(b.result)
                yield b.result,'projected-prefix'
        for b in gap.projections(p):
            if b.result not in seen:
                yield b.result,'projected-peak'
        for initial in gap.initial_copies(p):
            yield initial.result,'initial-copy'
        for initial in gap.initial_windows(p):
            yield initial.result,'initial-window'
        for q in ret.windows(p):
            if len(q)>len(p):
                yield q,'return-window'
        for q in ret.windows(p,active=True):
            if canonical(q,check=False):
                yield q,'active-return'
        for b in heads.fronts(p):
            yield b.result,'active-peak'
        for issue in reversed(list(violations(p,check=False))):
            for b in promo.transfers(p,issue=issue):
                yield b.apply(p),'ancestor-projection'
        for w in shield.shields(p):
            yield w.result,'seam-projection'
        for w in rebase.projections(p):
            yield w.result,'shift-projection'
        v=rebase.unroll(p)
        if v:
            yield v,'expanded-period'

    def _scalar(self,p: Row):
        if len(p)>=5 and p[1][0]==1:
            chain=parse_chain(p)
            if chain is not None:
                self.reasons[p]='rising-chain'
                return chain.materialize()
        if len(p)<=4 and natural(depths(p))==p:
            q,label=classify(p,check=self.verify)
            self.reasons[p]=label
            return q
        if len(p)==5 and len(p[0])>6 and natural(depths(p))==p:
            # A bounded number of representative rows even for very tall inputs.
            import ordinary_cells
            q=ordinary_cells.normalize(p,check=self.verify)
            if q is not None:
                self.reasons[p]='uniform-five'
                return q
        if len(p)>4 and all(not c[0] or c[:control(c)]==(c[0],)*control(c) for c in p):
            if natural(depths(p))==p:
                q=trees.scan(p,check=self.verify)
                if q is not None:
                    self.reasons[p]='decreasing-tree'
                    return q
        return super()._scalar(p)

    def _extra(self,solver,p: Row):
        if natural(depths(p))==p and max(map(control,p))>=3:
            short=critical.normalize(p)
            if short is not None:return short,'critical'
            gate3=cap.cap(p)
            if gate3:return gate3.result,'two-top-roots'
            for w in forest.forests(p):
                x=self.scalar(w.result)
                if x is not None:return x,'forest-'+w.mode
            q=ladder.solve(p)
            if q is not None:
                return q,'return-ladder'
            for w in deep.folds(p):
                x=self.scalar(w.result)
                if x is not None:
                    return x,'two-stage-fold'
            for w in fold.folds(p):
                q=w.result
                if canonical(q,check=False):
                    return q,'return-fold'
                if len(q)<len(p) or len(q)==len(p) and q>p:
                    x=self.scalar(q)
                    if x is not None:
                        return x,'return-fold'
            for proof,label in ((ahead.loop(p),'return-loop'),
                                (copies.projected(p),'return-copies')):
                if proof:
                    q=proof.result
                    if canonical(q,check=False):
                        return q,label
                    if len(q)<len(p) or len(q)==len(p) and q>p:
                        x=self.scalar(q)
                        if x is not None:
                            return x,label
            for w in endpoint.endpoints(p):
                q=w.result
                if len(q)<len(p) or q>p:
                    x=self.scalar(q)
                    if x is not None:
                        return x,'endpoint-return'
            for w,q in outer.windows(p):
                x=self.scalar(q)
                if x is not None:
                    return x,'double-return'
            for w in copies.contexts(p):
                x=self.scalar(w.result)
                if x is not None:
                    return x,'return-before-suffix'
            for b,c,e,q in erase(p):
                x=self.scalar(q)
                if x is not None:
                    return x,'smaller-sibling'
            for proof in rebase.rolls(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'fold-period'
            for proof in rebase.weaker(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'projected-sibling'
            for proof in rebase.crowds(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'projected-forest'
            for proof in ahead.ahead(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'expanded-sibling'
            for proof in ahead.slides(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'slide-copies'
            for q,rule in lifts(p):
                x=self.scalar(q)
                if x is not None:
                    return x,rule
            for proof in heads.next_trees(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'next-branch'
            for proof in heads.contexts(p,adjacent=True):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'next-prefix'
            for proof in gap.forks(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'split-references'
            for proof in fork.forks(p):
                if len(proof.result)<=len(p):
                    x=self.scalar(proof.result)
                    if x is not None:
                        return x,'late-branch'
            for proof in gap.across(p,grow=False):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'interval-split'
            for proof in spacer.raises(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'segment-replay'
            for proof,q in pump.raises(p):
                x=self.scalar(q)
                if x is not None:
                    return x,'seam-lift'
            for proof in bridge.lifts(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'interval-lift'
            q=bridge.shorten(p)
            if q:
                x=self.scalar(q)
                if x is not None:
                    return x,'periodic-slide'
            for proof in cycle.cycles(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'outer-cycle'
            for proof in shadow.shadows(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'shift-branch'
            for proof in shadow.contexts(p):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'shift-prefix'
            for proof in anchor.anchors(p,self.scalar):
                x=self.scalar(proof.result)
                if x is not None:
                    return x,'attached-subtree'
            q=oc.closure(p,self.scalar)
            if q:
                return q,'component-record'
            pair=fast(p)
            if pair:
                return pair
            for y in ret.windows(p):
                if len(y)<=len(p) and (len(y)<len(p) or y>p):
                    x=self.scalar(y)
                    if x is not None:
                        return x,'return-window'
            for y,rule in rep.insertions(p):
                if canonical(y):
                    return y,rule
            for y,rule in rep.shortenings(p):
                x=self.scalar(y)
                if x is not None:
                    return x,rule
            for x,rule in rep.active_prefixes(p,self.scalar):
                return x,rule
            ans=super()._extra(solver,p)
            if ans is not None:
                return ans
            run=promo.scan(p,steps=None if self.promotions else 1)
            if run:
                return run[0],'projection-scan'
            for proof,y in pump.collapses(p):
                x=self.scalar(y)
                if x is not None:
                    return x,'period-insertion'
            return self._promote(p)
        return super()._extra(solver,p)
