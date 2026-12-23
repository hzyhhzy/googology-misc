"""Copy a lower bound for a still active subtree to a higher ancestor.

See ordinary-promote.zh-CN.md. A projected last column may use the
outer anchor as its *control*, even if a direct ancestor cover would fail.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, chain, validate, expand, lower, depths, natural, covers
from ordinary_order import ends, canonical, first_violation
from ordinary_repeat import add_before


def insert(p: Row,a: int,block: Row):
    """Put a block immediately after a, preserving every earlier target."""
    return p[:a]+block+tuple(tuple(y+len(block) if y>a else y for y in c) for c in p[a:])


class Transfer(NamedTuple):
    a:int
    v:int
    d:int
    stop:int
    branch:Row       # from a+1 to the chosen terminal in absolute addresses
    block:Row        # new columns in their final absolute positions
    hit:int          # final outer control, zero for an ordinary cover

    def apply(self,p: Row):
        return insert(p,self.a,self.block)

    def check(self,p: Row,*,k=2,shielded=False):
        a,v,d,e,u,w,r=self
        assert e==a+len(u) and e>v>a
        assert v in range(a+1,e) and d>=1 and w and len(w)<=e-v
        if not shielded:
            assert not any(a in c[d+1:] for c in p[a:])
        t=p[:a]+u
        q=p[:a]+w
        validate(t)
        validate(q)
        assert a in chain(t,v,d-1)
        assert a+1==v or a+1 in chain(p,v,0)
        assert a+1 in chain(t,e,0)
        if u==p[a:e]:
            assert len(p)>e and p[e][0]>a
        else:
            assert t==lower(p[:e])
        pos=tuple(range(1,a))+(v,)+tuple(range(v+1,v+len(w)+1))
        if not r:
            assert covers(q,t,pos)
        else:
            assert r<=d+1 and a in chain(t,e,r-1) and q[-1][r-1]==a
            assert control(q[-1])==r and e==v+len(w)
            # Clear higher rows in the selected terminal of the inserted copy.
            low=t[:-1]+(t[-1][:r-1]+(a,)+(0,)*(len(t[0])-r),)
            assert covers(low,t,range(1,len(t)+1))
            assert covers(q[:-1],low[:-1],pos[:-1])
            assert all(pos[y-1] in chain(t,e,j) for j,y in enumerate(q[-1][:r-1]))
            image=tuple(range(1,a))+tuple(y+b*(e-a) for b in range(k+1)
                                         for y in range(v,e))
            assert covers(expand(q,k),expand(low,k),image)
        assert natural(depths(self.apply(p)))==self.apply(p)
        return True


def project(t: Row,a: int,v: int,d: int):
    """Use a consecutive set of images immediately following v."""
    out=[]
    for i in range(v+1,len(t)+1):
        col=[]
        for j,y in enumerate(t[i-1]):
            if y>=v:
                col.append(y-v+a)
                continue
            if i==len(t) and j<=d and a<=y and a in chain(t,i,j):
                w=tuple(col)+(a,)+(0,)*(len(t[0])-j-1)
                if not any(x==0 for x in col):
                    yield tuple(out)+(w,),j+1
            # Use the nearest ancestor strictly before a when the edge
            # would go outside v but not outside a.
            while y>=a:
                y=t[y-1][j]
            col.append(y)
        if not col[0]:
            return
        out.append(tuple(col))
    if out:
        yield tuple(out),0


def transfers(p: Row,*,verify=False,issue=None):
    if len(p)<3:
        return
    issue=issue or first_violation(p,check=False)
    if not issue:
        return
    d,a,v=issue
    if d<1 or p[a-1][d+1:]!=p[v-1][d+1:]:
        return
    if a+1!=v and a+1 not in chain(p,v,0):
        return
    if any(a in c[d+1:] for c in p[a:]):
        return
    last=ends(p)
    stop=last[v]
    seen=set()
    for e in range(stop,v,-1):
        if e<last[a+1]:
            t=p[:e]
        else:
            t=lower(p[:e])
            if len(t)<e or t[-1][0]<=a:
                continue
        for block,r in project(t,a,v,d):
            if block in seen:
                continue
            seen.add(block)
            b=Transfer(a,v,d,e,t[a:],block,r)
            q=b.apply(p)
            if q<=p or natural(depths(q))!=q:
                continue
            if verify:
                assert b.check(p)
            yield b


def immediate(p: Row):
    for w in transfers(p):
        q=w.apply(p)
        if canonical(q,check=False):
            return q

def scan(p: Row,*,steps=None,width=None,verify=False):
    """Try successive projections starting from the rightmost obstruction.

    Exhausting the search limit is not an answer. Each successful run ends
    with a direct intrinsic standardness test, even on the last permitted step.
    """
    from ordinary_order import violations
    from ordinary_siblings import erase
    budget=len(p) if steps is None else steps
    limit=max(32,4*len(p)) if width is None else width
    if len(p)>limit:return
    trace=[]
    for _ in range(budget):
        issues=list(violations(p,check=False))
        if not issues:
            break
        from ordinary_shadow import shadow
        w=None
        for issue in reversed(issues):
            if not issue.row:continue
            for v in transfers(p,issue=issue):
                if len(p)+len(v.block)>limit:continue
                if w is None:w=v
                q=v.apply(p)
                obstacle=first_violation(q,check=False)
                if not obstacle:
                    if verify:assert v.check(p)
                    return q,trace+[v]
                r,a,b=obstacle
                if not r or b==len(q):continue
                proof=shadow(q,a,b,r)
                if proof and canonical(proof.result,check=False):
                    if verify:assert v.check(p) and proof.check(q)
                    return proof.result,trace+[v,proof]
            if w and len(p)>10:break
        if not w:return
        if verify:assert w.check(p)
        trace.append(w)
        p=w.apply(p)
        while (t:=next(erase(p,verify=verify,covers=False),None)):
            trace.append(t)
            p=t.result
    if trace:
        if canonical(p,check=False):
            return p,trace
        from ordinary_shadow import shadows
        for proof in shadows(p):
            if canonical(proof.result,check=False):
                if verify:assert proof.check(p)
                return proof.result,trace+[proof]
