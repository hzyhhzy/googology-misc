"""An arbitrary-height final control over an ordinary second-row chain.

The cut is within the component connected to the first column by p2.
The high columns in all other components can be arbitrary.  The proof does
not require evaluating these subtrees, only the one-column-shorter prefix.
"""
from __future__ import annotations
from parents import Row, control, expand, standard, covers
from ordinary_order import canonical
from ordinary_repeat import same


def record(p: Row):
    """Unique last maximum of control among columns on this p2 component."""
    if not p:
        return False
    m=control(p[-1])
    if m<3 or any(not c[0] for c in p[1:]):
        return False
    seen=[False,True]
    for c in p[1:-1]:
        inside=seen[c[1]]
        if inside and control(c)>=m:
            return False
        seen.append(inside)
    return seen[p[-1][1]]


def boundary(s: Row,m: int):
    """Find the boundary using only prefixes of the one-root standard s."""
    h=len(s[0])
    gate=same(1,2,h)
    if len(s)==1 or control(s[1])<m:
        return s[:1]+(same(1,m,h),)
    i=1
    while i<len(s):
        if s[i]<gate or (s[i]==gate and (
                i+1==len(s) or s[i+1][:m]!=(i+1,)*m)):
            break
        i+=1
    q=s[:i]+(gate,same(i+1,m,h))
    assert q>s
    return q


def closure(p: Row,solve):
    if record(p):
        s=solve(p[:-1])
        if s:
            return boundary(s,control(p[-1]))


def check_lower(p: Row,s: Row,k=2):
    """Finite weakening before replacing the old prefix by a smaller root."""
    assert record(p) and standard(s)
    m=control(p[-1])
    q=boundary(s,m)
    assert q and standard(q) and s<q
    i=len(q)-(1 if len(q)==2 else 2)
    assert q[:i]==s[:i]
    u=p[-1][m-1]
    width=len(p)-u
    r=expand(p,k+1)
    if i==1:
        assert covers(expand(q,k),r,tuple(u+t*width for t in range(k+1)))
    else:
        t=p[:-1]+(same(1,2,len(p[0])),)+tuple(
            same(len(p)+j,m-1,len(p[0])) for j in range(k))
        im=tuple(range(1,len(p)))+tuple(u+j*width for j in range(1,k+2))
        assert covers(t,r,im)
        assert expand(q,k)==q[:i+1]+tuple(same(i+1+j,m-1,len(p[0])) for j in range(k))
    return True
