"""A two-row upper bound with separate targets for the bottom and the high rows.

Every source column has at most one positive entry strictly above row 1.
The marked cover may have an extra point just after a source position.
"""
from __future__ import annotations
from dataclasses import dataclass
from free_bms import Row,control,expand,marked,validate


def lo(q,i,t):
    while i>t:
        i=q[i-1][0]
    return i==t


def heights(p):
    if any(sum(bool(t) for t in c[1:])>1 for c in p):
        raise ValueError('more than one upper edge')
    return [0]+[control(c) if any(c[1:]) else 0 for c in p]


@dataclass(frozen=True)
class Cover:
    source: Row
    target: Row
    main: tuple[int,...]
    end: tuple[int,...]

    def check(self):
        p,q,x,y=self.source,self.target,self.main,self.end
        validate(p)
        assert validate(q)==(2 if q else 0) and marked(q)
        m=heights(p)
        assert len(x)==len(y)==len(p)+1 and x[0]==y[0]==0 and y[-1]<=len(q)
        for j,c in enumerate(p,1):
            assert y[j-1]<x[j]<=y[j] and lo(q,y[j],x[j])
            if c[0]:
                assert lo(q,x[j],y[c[0]])
            if m[j]:
                u=c[m[j]-1]
                assert q[x[j]-1][1]==y[u]
                if m[u]>=m[j]:
                    assert q[y[u]-1][1]==y[p[u-1][m[u]-1]]
        return True

    def prepare(self):
        p=self.source
        q=self.target[:self.main[-1]]
        # Clear an unused high cell and shorten a low edge along the chain.
        if p and control(p[-1])==1:
            q=q[:-1]+((self.main[p[-1][0]],0),)
        return q

    def step(self,k):
        p,x,y=self.source,self.main,self.end
        q=self.prepare()
        m=control(p[-1])
        a=list(x[:-1])
        b=list(y[:-1])
        if m:
            u=p[-1][m-1]
            w=len(q)-(x[u] if m==1 else y[u])
            for j in range(1,k+1):
                for i in range(u,len(p)):
                    a.append((y[i] if i==u and m>1 else x[i])+j*w)
                    b.append(y[i]+j*w)
        return Cover(expand(p,k),expand(q,k) if m else q[:-1],tuple(a),tuple(b))


def upper(p,*,all_gaps=True):
    """Build a marked cover. A superfluous rise gap can be omitted freely."""
    m=heights(p)
    need=set()
    forbid=set()
    for j,r in enumerate(m[1:],1):
        if r:
            u=p[j-1][r-1]
            if m[u]:
                (forbid if m[u]>=r else need).add(u)
    gaps=(need-forbid) if all_gaps else set()
    q=[]
    x=[0]
    y=[0]
    for j,c in enumerate(p,1):
        # A contiguous low chain works regardless of the original low links.
        q.append((len(q),y[c[m[j]-1]] if m[j] else 0))
        x.append(len(q))
        if j in gaps:
            q.append((len(q),0))
        y.append(len(q))
    return Cover(p,tuple(q),tuple(x),tuple(y))
