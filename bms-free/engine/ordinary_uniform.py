"""Certificates uniform in selected row multiplicities. Absolute addresses.

Step.result is a new ordinary table of the same rank. Every unlisted row
may be repeated independently in both endpoints of a step. See
ordinary-uniform.zh-CN.md for the row restrictions and the search tree.
"""
from __future__ import annotations
from typing import NamedTuple
from functools import lru_cache
from parents import Row, control, depths, natural, standard, chain, fmt, validate
from ordinary_order import canonical, violations
from ordinary_four_all import classify,form
from ordinary_stretch import stretch
from ordinary_repeat import same
from ordinary_siblings import erase
import original_solver as r
from partial import sub


class Step(NamedTuple):
    result: Row
    rule: str
    fixed: tuple[int,...]=()


class Certificate(NamedTuple):
    result: Row
    fixed: frozenset[int]
    steps: tuple[Step,...]


def at(x):
    return control(x)


def last(p):
    return at(p[-1])


def root(p:Row):
    return p[-1][last(p)-1]


def bound(p,a,d):
    """References to a after a change at row d are allowed through d+1."""
    return (d+1,) if p and d<len(p[0]) and any(c[d]==a for c in p) else ()


def short(p):
    q,tag=classify(p,check=False)
    keep=[]
    if len(p)==4 and all(c[0] for c in p[1:]):
        d,e,r0,i,j,m=form(p)
        if r0>d and m<=r0:
            if e==r0:
                if tag=='mixed-four' and m>j:
                    keep.append(j+1)
                if tag in ('mixed-four','peak','gate') and m>d:
                    keep.append(d+1)
            elif e and i!=j and j>=e+1:
                keep.append(e+1)
    return Step(q,'four/'+tag,tuple(keep))


def basic(p):
    if len(p)<=4:return short(p)
    if canonical(p,check=False):return Step(p,'standard')
    m=last(p)
    if m>max(map(control,p[:-1])):
        return Step((p[0],same(1,m,len(p[0]))),'first-peak')


def copy_guard(w,suffix=()):
    return ((w.f,) if w.f>1 else ())+(
        (w.d+1,) if w.m>w.d else bound(suffix,w.a,w.d))


def transfer_guard(p,w,shift=False):
    a,v,d,e,u,block,hit=w
    fixed=bound(p[a:],a,d) if not shift else (d+1,)
    if u!=p[a:e]:fixed+=(at(p[e-1]),)
    if hit:fixed+=(hit,)
    return fixed


def head_guard(p,w,adjacent=False):
    a=w.a
    m=last(p)
    return ((w.t if adjacent else w.j+1),)+((m,) if m and root(p)==a else ())


def before(p):
    """Relatively inexpensive rules. All calls are on ordinary inputs."""
    n=len(p)
    m=last(p)
    # Replace a whole initial portion by its last column as a new root.
    d=0
    for i in range(1,n-1):
        d=max(d,at(p[i]))
        if any(0<y<=i for c in p[i+1:] for y in c):continue
        u=i+1
        heights=[at(c) for c in p[u:] if u in c]
        if heights and min(heights)>d:
            yield Step(sub(p,i,n),'initial')
    for w in erase(p,covers=False):
        yield Step(w.result,'sibling')
    for q,label in r.lifts(p):
        u=next(j for j,(c,v) in enumerate(zip(p,q),1) if c!=v)
        t=p[u].count(u)
        yield Step(q,label,bound(p[u+1:],u,t))
    for w in r.spacer.raises(p):
        x=w.step
        e=len(x.p)
        # The auxiliary goal with its last control repeated may be cut back.
        yield Step(w.result,'spacer',bound(w.result[x.b:],x.b,x.r))
    for w in r.shadow.shadows(p):
        yield Step(w.result,'shadow')
    for w in r.ahead.slides(p):
        yield Step(w.result,'slide')
    for a in range(1,n-1):
        q=r.rep.bypass(p,a)
        if q:yield Step(q,'bypass')
        z=r.rep.open_bypass(p,a)
        if z:
            e,cut,q=z
            d=p[a].count(a)
            fixed=bound(p[e:],a,d)+((at(p[e-1]),) if cut else ())
            yield Step(q,'open',fixed)
    for w in r.shadow.contexts(p):
        yield Step(w.result,'shadow-context',bound(p[w.end:],w.part.a,w.part.d))
    for w in r.bridge.lifts(p):
        fixed=(at(p[w.end-1]),)+bound(w.result[w.start:],w.start,w.t)
        yield Step(w.result,'bridge',fixed)
    for w in erase(p):
        yield Step(w.result,'sibling-cover')
    for w in r.fold.folds(p):
        yield Step(w.result,'fold',(w.f,at(p[w.e-1])))
    w=r.copies.projected(p)
    if w:yield Step(w.result,'copies',copy_guard(w))
    for w in r.copies.contexts(p):
        yield Step(w.result,'copy-context',copy_guard(w.step,p[len(w.step.p):]))
    for w,q in r.outer.windows(p):
        yield Step(q,'outer',(w.d+1,)+((w.f,) if w.f>1 else ()))
    for w in r.endpoint.endpoints(p):
        yield Step(w.result,'endpoint',(m,)+((w.f,) if w.f>1 else ()))
    for w in r.heads.next_trees(p):
        yield Step(w.result,'next',head_guard(p,w,True))
    for w in r.cycle.cycles(p):
        yield Step(w.result,'cycle',(m,w.d+1))
    for w,q in r.pump.raises(p):
        yield Step(q,'pump-tail',(m,last(q),last(w.goal)))
    for w in r.rebase.rolls(p):
        yield Step(w.result,'roll',(at(p[w.stop-1]),))
    for w in r.rebase.weaker(p):
        yield Step(w.result,'weak',transfer_guard(w.result,w.witness))
    for w in r.rebase.crowds(p):
        yield Step(w.result,'crowd',transfer_guard(w.result,w.project))
    for w in r.gap.forks(p):
        yield Step(w.result,'fork',(w.t,)+((m,) if w.cut else ()))
    for w in r.ahead.ahead(p):
        yield Step(w.result,'ahead',(m,))
    for w in r.heads.contexts(p,adjacent=True):
        yield Step(w.result,'next-context',head_guard(p[:len(w.part.result)],w.part,True))
    w=r.ahead.loop(p)
    if w:yield Step(w.result,'loop',(m-1,m))


def after(p):
    n=len(p)
    m=last(p)
    for w in r.heads.projects(p):
        yield Step(w.result,'head',head_guard(p,w))
    for w in r.heads.contexts(p):
        yield Step(w.result,'head-context',head_guard(p[:len(w.part.result)-1],w.part))
    for w in r.gap.initial_copies(p):
        t=w.result[w.a].count(w.a)
        yield Step(w.result,'first-copy',(t,) if t>w.e else ())
    for w in r.gap.initial_windows(p):
        j=w.part
        t=j.result[j.a].count(j.a)
        fixed=(t,) if t>j.e else ()
        if w.mode=='closed':fixed+=bound(p[w.end:],j.a,min(j.e,t))
        yield Step(w.result,'window',fixed)
    for w in r.gate.gates(p):
        if w.mode in ('cut','split'):fixed=(m,)
        elif w.mode=='later':fixed=bound(p[w.stop:],w.a,w.t)
        else:fixed=()
        yield Step(w.result,'gate',fixed)
    for w in r.copies.direct(p):
        yield Step(w.result,'direct',(w.d+1,))
    for w in r.copies.contexts(p,grow=True):
        yield Step(w.result,'copy-context',copy_guard(w.step,p[len(w.step.p):]))
    for w,q in r.outer.windows(p,reverse=True):
        yield Step(q,'outer',(w.d+1,)+((w.f,) if w.f>1 else ()))
    for w in r.gap.seam_splits(p):
        yield Step(w.result,'seam',(w.r+1,w.t+1,m))
    for w in r.shield.shields(p):
        yield Step(w.result,'shield',transfer_guard(p,w.transfer,True))
    for w in r.rebase.projections(p):
        fixed=transfer_guard(p,w.transfer,True)
        if w.mode=='return':fixed+=(m,)
        yield Step(w.result,'shift',fixed)
    for v in reversed(list(violations(p,check=False))):
        for w in r.promo.transfers(p,issue=v):
            yield Step(w.apply(p),'project',transfer_guard(p,w))
    for w in r.heads.fronts(p):
        yield Step(w.result,'front')


def extra(p):
    m=last(p)
    for w in r.gap.across(p):
        fixed=(w.t,at(p[w.e-1]))
        if w.upper=='period':fixed+=(m,last(w.result))
        yield Step(w.result,'across',fixed)
    for w in r.fork.forks(p):
        fixed=(w.t,)
        if w.down=='bridge':fixed+=(at(p[w.e-1]),)
        if w.up=='period':fixed+=(m,last(w.result))
        yield Step(w.result,'late',fixed)
    for w in r.gap.projections(p):
        yield Step(w.result,'projected-gap',(w.t,)+((m,) if w.cut else ()))
    q=r.bridge.shorten(p)
    if q:yield Step(q,'periodic',(m,last(q)))
    for w,q in r.pump.collapses(p,nodes=30):
        yield Step(q,'pump',(m,last(q),last(w.goal)))
    for i in range(1,len(p)):
        for e in range(i,(len(p)+i-1)//2+1):
            q=r.rep.unrepeat(p,i,e)
            if q:yield Step(q,'unrepeat')


def available(p,check=False):
    v=basic(p)
    if v:
        yield v
        return
    for fn in [before,after,extra]:
        for w in fn(p):
            if check and natural(depths(w.result))!=w.result:
                continue
            yield w

def prepend(v,proof):
    return Certificate(proof.result,proof.fixed.union(v.fixed),(v,)+proof.steps)


def search(p: Row,*,nodes=28,depth=3,width=16):
    """Look for a finite path, then accumulate the restrictions on row lengths."""
    seen={}
    def visit(p,left):
        nonlocal nodes
        if seen.get(p,-1)>=left or nodes<=0:return
        v=basic(p)
        if v:
            return Certificate(v.result,frozenset(v.fixed),(v,))
        seen[p]=left
        nodes-=1
        for methods in [(before,),(after,extra)]:
            bucket={}
            for fn in methods:
                for w in fn(p):
                    q=w.result
                    cost=int(len(q)>len(p) or len(q)==len(p) and q<=p)
                    if cost>left or len(q)>width or seen.get(q,-1)>=left-cost:continue
                    if q in bucket:
                        if len(w.fixed)<len(bucket[q].fixed):bucket[q]=w
                        continue
                    if natural(depths(q))!=q:continue
                    if not cost:
                        cert=visit(q,left)
                        if cert:return prepend(w,cert)
                        if nodes<=0:return
                    elif canonical(q,check=False):
                        return Certificate(q,frozenset(w.fixed),(w,))
                    else:
                        bucket[q]=w
            if bucket:
                def score(w):
                    errors=list(violations(w.result,check=False))
                    return (w.rule=='front',len(errors),w.rule=='seam',
                            -errors[0].earlier,len(w.result),len(w.fixed))
                for w in sorted(bucket.values(),key=score):
                    cert=visit(w.result,left-1)
                    if cert:return prepend(w,cert)
                    if nodes<=0:return
    return visit(p,depth)


def check(p,cert,*,again=False):
    assert cert.steps and cert.result==cert.steps[-1].result
    assert standard(cert.result) and canonical(cert.result)
    assert p<=cert.result and (p==cert.result)==standard(p)
    assert last(p)==last(cert.result)
    assert cert.fixed==frozenset(j for w in cert.steps for j in w.fixed)
    h=len(p[0])
    assert all(1<=j<=h for j in cert.fixed)
    for step in cert.steps:
        if again:assert step in available(p)
        q=step.result
        assert natural(depths(q))==q
        p=q
    return True


def instance(p: Row,cert: Certificate,multiplicities):
    """Independently regenerate each lifted rewrite at a chosen set of lengths."""
    m=tuple(multiplicities)
    assert all(m[i-1]==1 for i in cert.fixed)
    original=p
    p=stretch(p,m)
    for w in cert.steps:
        q=stretch(w.result,m)
        if w.rule=='pump':
            u=next(t for t,z in r.pump.collapses(original,nodes=30) if z==w.result)
            proof=r.pump.Pump(stretch(u.goal,m),u.image)
            if not proof.check(p,q):return w,p,q
        elif not any(t.result==q and t.rule==w.rule for t in available(p)):
            return w,p,q
        p=q
        original=w.result
    assert standard(p)
    return None
