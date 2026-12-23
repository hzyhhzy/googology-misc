"""Rewrites that are still sound when the first root is joined at rows <= d.

Therefore a suffix using that root through d+1 can be left in place.
No equality without a witness is inferred from the two isolated ranks.
See ordinary-under.zh-CN.md. All inputs use absolute parent addresses.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, expand, chain, compressed_path, natural, depths
from ordinary_copies import relative
from ordinary_siblings import erase,via_cover
from ordinary_order import violations
from periodic import witness
import flex
import ordinary_uniform as un
import original_solver as r


def put(p:Row,base:Row):
    """Keep base, using its final column in place of the root of p."""
    return base+relative(p[1:],1,len(base))


def exact(p:Row,d:int):
    """Does a single nontrivial expansion commute with put?"""
    m=control(p[-1])
    return len(p)>1 and (not m or p[-1][m-1]!=1 or m>d)


def path(p:Row,q:Row,d:int):
    """A literal descent using no active shallow cut at the initial root."""
    hits=compressed_path(q,p)
    if hits is None:return False
    for h in hits:
        if h.width==len(q):continue
        j=control(h.final)
        if j<=d and h.final[j-1]==1:return False
    return True


def sibling(p,w,d):
    b,c,e,q=w
    if b<=1:return False
    a=q[:e-(c-b)]
    z=p[:c-1]
    return ((a!=z and path(a,z,d)) or
            (exact(a,d) and via_cover(a,z,b)))


def transfer(p,w,d):
    if w.a==1 and w.d<d:return False
    if w.branch!=p[w.a:w.stop] and not exact(p[:w.stop],d):return False
    return True


def test(p:Row,s:un.Step,d:int):
    """Sufficient conditions only. Assumes s really is a move on p."""
    k=s.rule
    q=s.result
    if p==q:return True
    if any(not c[0] for c in p[1:]+q[1:]):return False
    if k in ('merge-lift','repeat-lift','unrepeat','front'):return True
    if k=='bypass':
        return any(r.rep.bypass(p,a)==q and (a>1 or p[a].count(a)>=d)
                   for a in range(1,len(p)))
    if k=='open':
        for a in range(1,len(p)-1):
            w=r.rep.open_bypass(p,a)
            if w and w[-1]==q and (a>1 or p[a].count(a)>=d):return True
    if k in ('sibling','sibling-cover'):
        return any(w.result==q and sibling(p,w,d) for w in erase(p))
    if k=='ahead':
        return (exact(p,d) and exact(q,d) and
                any(w.result==expand(q,1) and sibling(expand(p,1),w,d)
                    for w in erase(expand(p,1)) if w.through>=len(p)
                    and w.retained<=un.root(p)))
    if k=='spacer':
        return any(w.result==q and exact(w.step.q,d) and path(w.step.q,w.step.g,d)
                   for w in r.spacer.raises(p))
    if k=='bridge':
        return any(w.result==q and exact(p[:w.end],d) for w in r.bridge.lifts(p))
    if k=='shadow':
        return any(w.result==q and (w.a>1 or w.d>=d) and path(q,w.gate,d)
                   for w in r.shadow.shadows(p))
    if k=='shift':
        return any(w.result==q and transfer(p,w.transfer,d)
                   for w in r.rebase.projections(p))
    if k=='shield':
        return any(w.result==q and transfer(p,w.transfer,d) for w in r.shield.shields(p))
    if k=='project':
        return any(w.apply(p)==q and transfer(p,w,d) for issue in violations(p,check=False)
                   for w in r.promo.transfers(p,issue=issue))
    if k=='weak':
        return any(w.result==q and transfer(q,w.witness,d) for w in r.rebase.weaker(p))
    if k=='copies':
        w=r.copies.projected(p)
        return w is not None and w.result==q and (w.a>1 or w.d>=d)
    if k=='fold':
        return any(w.result==q and (w.a>1 or w.first or control(p[w.b-1])>=d)
                   for w in r.fold.folds(p))
    if k=='roll':
        return any(w.result==q and exact(q[:w.stop+len(q)-len(p)],d) for w in r.rebase.rolls(p))
    if k=='cycle':
        return any(w.result==q and (w.a>1 or w.d>=d) and w.start==w.v+1 and path(q,w.gate,d)
                   for w in r.cycle.cycles(p))
    if k=='next':
        return any(w.result==q and path(q[:w.a+2],w.larger[:w.a+2],d)
                   for w in r.heads.next_trees(p))
    if k=='gate':
        return any(w.result==q and (w.a>1 or w.t>=d) for w in r.gate.gates(p))
    if k=='periodic':
        # The short direction must keep the common first root fixed.
        v=next(violations(p,check=False))
        if not (v.earlier>1 and exact(p,d) and exact(q,d)):return False
        frame=witness(p,q,nodes=2500) or flex.witness(p,q,nodes=2500)
        return frame is not None and frame.positions(0)[0]==1
    if k=='pump' or k=='pump-tail':
        it=r.pump.collapses(p,nodes=30) if k=='pump' else r.pump.raises(p)
        for w,y in it:
            if y!=q or w.image[0]!=1:continue
            if un.root(q)==1:
                pos=w.image[-1]
                u=expand(w.goal,1,limit=pos)
                if any(1 not in chain(u,pos,j) for j in range(d)):continue
            if (exact(p,d) and exact(q,d) and exact(w.goal,d)
                and path(expand(q,w.span(q)),w.goal,d)):return True
    return False


class Under(NamedTuple):
    end:int
    d:int
    chain:tuple[un.Step,...]
    result:Row

    def verify(self,p:Row,k=2):
        end,d,steps,q=self
        x=p[:end]
        assert d>=0 and end<len(p)
        assert not any(1<u<=end or u==1 and i>d+1
                       for c in p[end:] for i,u in enumerate(c,1))
        for s in steps:
            assert test(x,s,d)
            assert any(s in fn(x) for fn in (un.before,un.after,un.extra))
            x=s.result
        assert q==x+relative(p[end:],end+1,len(x)+1)
        # Change the copies right to left. Check the final identities exactly.
        u=expand(p,k)
        m=control(p[-1])
        a=p[-1][m-1] if m else len(p)
        for t in (range(k,-1,-1) if a==1 else [0]):
            b=1+t*(len(p)-a)
            old=put(p[:end],u[:b])
            assert u[:len(old)]==old and control(u[b-1])<=d
            new=put(x,u[:b])
            u=new+relative(u[len(old):],len(old)+1,len(new)+1)
        assert u==expand(q,k)
        return True


def prove(p:Row,d:int):
    """Try a known finite chain, expanding short formulas into elementary rules."""
    cf=un.search(p)
    if not cf:return
    result=[]
    for s in cf.steps:
        if s.result==p:continue
        if s.rule.startswith('four/'):
            # Seek another elementary derivation, not a hypothesis on four columns.
            if s.rule!='four/gate':return
            t=next((t for t in un.before(p) if t.rule=='copies' and test(p,t,d)),None)
            if not t:return
            u=next((u for u in un.before(t.result)
                    if u.result==s.result and test(t.result,u,d)),None)
            if not u:return
            result.extend((t,u))
        elif test(p,s,d):result.append(s)
        else:return
        p=s.result
    if result:return tuple(result)


def windows(p:Row):
    if len(p)<4:return
    for end in range(len(p)-1,2,-1):
        if any(1<t<=end for c in p[end:] for t in c):continue
        if any(not c[0] for c in p[1:end]):continue
        d=max((i for c in p[end:] for i,y in enumerate(c) if y==1),default=0)
        if not d:continue
        w=prove(p[:end],d)
        if w:
            y=w[-1].result
            q=y+relative(p[end:],end+1,len(y)+1)
            if natural(depths(q))==q:
                yield Under(end,d,w,q)
