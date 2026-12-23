"""Short chains of rank-preserving ordinary BM4 rewrites.

The search limits are heuristic. A returned path ends in an independently
checked standard form. Only elementary rules are used within a path.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, depths, natural, standard, validate
from ordinary_order import violations, canonical
from ordinary_four_all import classify
from ordinary_repeat import same


class Step(NamedTuple):
    rule:str
    result:Row


def simple(p: Row):
    import original_solver as r
    for w in r.erase(p,covers=False):
        yield w.result,'smaller-sibling'
    for w in r.shadow.shadows(p):
        yield w.result,'shift-branch'
    yield from r.lifts(p)
    for w in r.spacer.raises(p):
        yield w.result,'segment-replay'
    for w,q in r.pump.raises(p):
        yield q,'seam-lift'
    for w in r.deep.folds(p):
        yield w.result,'two-stage-fold'
    for w in r.fold.folds(p):
        yield w.result,'return-fold'
    for w,q in r.outer.windows(p):
        yield q,'double-return'
    for w in r.copies.contexts(p):
        yield w.result,'return-before-suffix'
    w=r.copies.projected(p)
    if w:yield w.result,'return-copies'
    for w in r.gate.gates(p):
        yield w.result,'shift-high-reference'
    for w in r.cycle.cycles(p):
        yield w.result,'outer-cycle'
    for w in r.rebase.rolls(p):
        yield w.result,'fold-period'
    for w in r.rebase.weaker(p):
        yield w.result,'projected-sibling'
    for w in r.endpoint.endpoints(p):
        yield w.result,'endpoint-return'
    for w in r.heads.next_trees(p):
        yield w.result,'next-branch'
    for w in r.shadow.contexts(p):
        yield w.result,'shift-prefix'
    for w in r.ahead.slides(p):
        yield w.result,'slide-copies'
    for w in r.bridge.lifts(p):
        yield w.result,'interval-lift'


def others(p: Row):
    import original_solver as r
    for w in r.erase(p):
        yield w.result,'smaller-sibling'
    for w in r.gap.across(p,grow=False):
        yield w.result,'interval-split'
    for w in r.fork.forks(p):
        yield w.result,'late-branch'
    yield from r.rep.shortenings(p)
    for w in r.ahead.ahead(p):
        yield w.result,'expanded-sibling'
    for w in r.rebase.crowds(p):
        yield w.result,'projected-forest'
    for w in r.heads.contexts(p,adjacent=True):
        yield w.result,'next-prefix'
    for w in r.gap.forks(p):
        yield w.result,'split-references'
    for q in r.ret.windows(p):
        yield q,'return-window'


def growing(p: Row,extended=False):
    import original_solver as r
    for w in r.heads.projects(p):
        yield w.result,'projected-head'
    for w in r.gap.initial_copies(p):
        yield w.result,'initial-copy'
    for w in r.heads.contexts(p):
        yield w.result,'projected-prefix'
    for w in r.gap.initial_windows(p):
        yield w.result,'initial-window'
    for w in r.copies.direct(p):
        yield w.result,'high-return'
    for w in r.copies.contexts(p,grow=True):
        yield w.result,'return-before-suffix'
    for w in r.gap.seam_splits(p):
        yield w.result,'split-before-seam'
    for w in r.shield.shields(p):
        yield w.result,'seam-projection'
    for w in r.rebase.projections(p):
        yield w.result,'shift-projection'
    for issue in reversed(list(violations(p,check=False))):
        for w in r.promo.transfers(p,issue=issue):
            yield w.apply(p),'ancestor-projection'
    for w in r.heads.fronts(p):
        yield w.result,'active-peak'
    if extended:
        for w in r.gap.across(p):
            yield w.result,'interval-split'
        for w in r.fork.forks(p):
            yield w.result,'late-branch'
        for w in r.gate.gates(p):
            yield w.result,'shift-high-reference'
        for w,q in r.outer.windows(p,reverse=True):
            yield q,'double-return'
        yield from r.rep.insertions(p)


def direct(p: Row):
    if len(p)<=4:
        q,label=classify(p,check=False)
        return Step('four/'+label,q)
    m=control(p[-1])
    if m>max(map(control,p[:-1])):
        return Step('first-peak',(p[0],same(1,m,len(p[0]))))
    return None


def verify(p: Row,path):
    """Reconstruct the hypotheses, ignoring all search priorities and limits."""
    validate(p)
    assert natural(depths(p))==p
    for label,q in path:
        if direct(p)!=Step(label,q):
            assert any((q,label) in fn(p) for fn in (simple,others,lambda t:growing(t,True)))
        assert natural(depths(q))==q
        validate(q)
        p=q
    assert canonical(p,check=False) and standard(p)
    return True


def search(p: Row,*,nodes=20,promotions=2,extended=False,width=None,
           start_wider=False,check=True):
    """A tuple of steps, or None when no path was found within this budget."""
    if check:
        validate(p)
        if natural(depths(p))!=p:raise ValueError('expected ordinary parent addresses')
    if width is None:width=max(16,2*len(p))
    seen=set()

    def visit(p,left,first):
        nonlocal nodes
        if p in seen or nodes<=0:return
        if canonical(p,check=False):return ()
        proof=direct(p)
        if proof:return (proof,)
        seen.add(p)
        nodes-=1
        if not first:
            for fn in ((simple,others) if extended else (simple,)):
                for q,label in fn(p):
                    cost=int(len(q)>len(p) or len(q)==len(p) and q<=p)
                    if cost>left or len(q)>width or q in seen:continue
                    if natural(depths(q))!=q:continue
                    tail=visit(q,left-cost,False)
                    if tail is not None:return (Step(label,q),)+tail
                    if nodes<=0:return
        if not left:return
        todo=[]
        batch=set()
        for q,label in growing(p,extended):
            if q in batch or len(q)>width or q in seen:continue
            batch.add(q)
            if natural(depths(q))!=q:continue
            problems=list(violations(q,check=False))
            if not problems:return (Step(label,q),)
            score=(len(problems),-problems[0].earlier,len(q))
            todo.append((score,Step(label,q)))
        for _,step in sorted(todo,key=lambda item:item[0]):
            tail=visit(step.result,left-1,False)
            if tail is not None:return (step,)+tail
            if nodes<=0:return

    path=visit(p,promotions,start_wider)
    if check and path is not None:verify(p,path)
    return path
