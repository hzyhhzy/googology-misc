"""Separate only the potentially matching rows of an ordinary table.

See ordinary-sparse.zh-CN.md.  Parent addresses here, not the numerical
columns accepted by ordinary.py.  Per-position levels are proof data.
"""
from __future__ import annotations
from parents import Row, chain
from ordinary_separate import at
from ordinary_order import ends


def incoming(p:Row):
    e=[2]*len(p)
    for c in p:
        for j,u in enumerate(c,1):
            if u:e[u-1]=max(e[u-1],j)
    return tuple(e)


def risks(p:Row):
    """An ancestor and descendant determine at most one exposed row."""
    levels=incoming(p)
    out=[set() for _ in p]
    for y,c in enumerate(p,1):
        for j in range(2,len(c)):
            if c[j-2]<=c[j-1]:continue
            for i in chain(p,y,j-2):
                if i<=c[j-1]:break
                if levels[i-1]>j and p[i-1][j-1]==c[j-1]:
                    out[i-1].add(j)
    return tuple(tuple(sorted(r,reverse=True)) for r in out)


def prepare_sparse(p:Row,*,verify=False,k=1):
    q=p
    marks=[1]*len(p)
    cuts=risks(p)
    for a in range(len(p)-1,0,-1):
        for j in cuts[a-1]:
            op=at(q,a,j+1)
            assert op
            if verify:assert op.verify(q,k)
            marks.insert(a,j)
            q=op.result
    assert len(q)<=1+len(p)*(len(p)-1)//2
    return q,tuple(marks)


def move_marks(marks,z):
    if z.s==1:return marks[:z.a-1]+marks[z.v-1:]
    return marks[:z.a]+(1,)*(z.x-z.v)+marks[z.start-1:]


def pairs_ok(p:Row,limits,frozen,marks):
    """Additional invariant on the rows skipped in the separation."""
    assert len(p)==len(marks)
    end=ends(p)
    for i,(e,f,r) in enumerate(zip(limits,frozen,marks),1):
        assert 1<=r<e
        if e==r+1:continue
        for y in range(i+1,end[i]+1):
            c=p[y-1]
            for j in range(r+1,e):
                if c[j-1]!=p[i-1][j-1] or i not in chain(p,y,j-2):continue
                if y==f and c[j:]<=p[i-1][j:]:continue
                last=c[j-2]
                assert (not c[j-1] and end[y]==y
                        and any(frozen[t-1]>=y for t in range(i,last+1))),(
                            "skipped row",i,r,e,f,y,j)
    return True
