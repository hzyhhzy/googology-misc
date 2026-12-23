"""Check proposed structural conditions for marked_core at one state.

The checks are intentionally redundant. They do not prove preservation.
"""
from __future__ import annotations

from parents import Row, chain, control, diagonal, validate
from ordinary_total import local, boundary
from marked_core import ends, Labels, render
from marked_prefix import ordinary
from marked_spans import spans


def interior(p:Row,i:int,last:int):
    return tuple(tuple(y-i+1 if y>=i else 0 for y in c) for c in p[i-1:last])


def regular_end(p:Row,i:int,last:int,start:int|None=None):
    """No interleaving internal first-row edges and no skipped internal
    targets in the higher rows. Edges leaving [i,last] are not tested.
    """
    if start is None:start=i+1
    for k in range(start,last+1):
        for r,b in enumerate(p[k-1]):
            if b<i:continue
            if not r:
                if any(i<=c[0]<b for c in p[max(b,start-1):k-1]):return False
            else:
                for a in chain(p,k,r-1):
                    if a<=b:break
                    if p[a-1][r]<b:return False
    return True


def heights(p:Row,f:list[int]):
    e=[1]*len(f)
    for j,c in enumerate(p,1):
        for s,b in enumerate(c,1):
            if b and j>f[b] and s>e[b]:e[b]=s
    return e


def until(p:Row,i:int,row:int=2):
    w=next((j for j in range(len(p),i,-1) if i in p[j-1][row-1:]),i)
    if w==i:return i
    return next(r for l,r in spans(p,i) if l<=w<=r)


def obstruction(p:Row,t:Labels,n:int,*,details=True):
    if not p:return
    h=validate(p)
    if len(p)+1!=len(t) or t[0]!=0:return 'size',len(p),t
    if t[1]<=0 or any(prev<0 and not z for prev,z in zip(t,t[1:])):
        return 'owner',t
    alive=[z for z in t if z>0]
    if sorted(set(alive))!=alive or max(alive,default=0)>n:return 'order',t
    f=ends(t)
    e=heights(p,f)
    original=0
    for i,c in enumerate(p,1):
        if t[i]:original=i
        for b in c:
            if b and (t[b]<0 or not t[b] and b<original):return 'private',i,b
        if t[i]<0:
            if control(c)!=1 or t[c[0]]!=-t[i]:return 'control',i,t[i],c
        if t[i]<=0:continue
        z=f[i]
        if z>i:
            if any(y[0]<i for y in p[i:z]):return 'child',i,z
            if details:
                q=diagonal(h,i-1)+p[i-1:z]
                if not ordinary(q):return 'private-ordinary',i,z
                if not local(q[:-1],i):return 'local',i,z
                if not local(boundary(q,z,i),i):return 'boundary',i,z
        if e[i]<=1:continue
        u=c[0]
        d=next((s for s,v in enumerate(c,1) if v!=u),h+1)
        if not u or d<e[i]:return 'short',i,u,e[i],d
        last=until(p,i)
        for j in range(i+1,last+1):
            y=p[j-1]
            for s,b in enumerate(y,1):
                if not u<=b<i:continue
                if b==u and j==last and control(y)==s:continue
                if b==u and j==z and y[s:]<=c[s:]:continue
                return 'interval',i,u,e[i],d,z,last,j,s,b
        cuts=spans(p,i)
        for m in range(3,e[i]+1):
            w=next(j for j in range(len(p),z,-1) if i in p[j-1][m-1:])
            lo,hi=next((x,y) for x,y in cuts if x<=w<=y)
            s=control(p[hi-1])
            if 0<s<m and p[hi-1][s-1]==i and not regular_end(p,i,hi,lo):
                return 'end',i,u,e[i],d,lo,hi,s,m
    if (len(p)-1).bit_length()>n-1:return 'total',n,len(p)
    for i,z in enumerate(t):
        if z>0 and (f[i]-i).bit_length()>max(0,n-z-1):
            return 'width',i,z,f[i]-i,n


def verify_state(p:Row,t:Labels,n:int,*,details=True):
    why=obstruction(p,t,n,details=details)
    if why:raise AssertionError((render(p,t),why))
    return True

def verify_slots(t:Labels,slots:Labels,n:int):
    """A monotone positional label is independent of the name of a power root."""
    assert len(slots)==len(t) and slots[0]==t[0]==0
    count=0
    for i,(z,s) in enumerate(zip(t[1:],slots[1:]),1):
        prev=slots[i-1]
        assert 1<=s<=n and s>=prev,(i,s,prev,n)
        if z>0:assert s==z and s>prev
        if not z:assert s==prev and t[i-1]>=0
        count=count+1 if prev==s else 1
        assert (count-1).bit_length()<=max(0,n-s-1),(i,s,count,n)
    if n:assert (len(t)-2).bit_length()<=n-1
    return True
