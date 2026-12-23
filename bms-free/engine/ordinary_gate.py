"""Insert a column so an old block becomes independent of a high return.

Only original BM4 (absolute parent addresses). Covers, descents and the
choice of incoming edges are specified in ordinary-gate.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, covers, depths, natural, expand, chain, validate
from ordinary_siblings import reaches
from ordinary_heads import head
from ordinary_gap import erase_gap
from ordinary_repeat import same


def insert_sample(q: Row,a:int,b:int,t:int):
    """Before the first child at b+1 insert a tree obtained by descent."""
    h=len(q[0])
    k=q[:b]+((b,)*(t-1)+same(a,1,h-t+1),)
    assert reaches(q[:b+1],k,verify=True)
    z=expand(k,1)[:b+(b-a)]
    assert reaches(q[:b+1],z,verify=True)
    w=z+tuple(tuple(y+int(y>b)*(b-a) for y in c) for c in q[b:])
    validate(w)
    return w


class Gate(NamedTuple):
    a:int
    b:int
    t:int
    stop:int
    mode:str
    result:Row

    def verify(self,p: Row,k=2):
        a,b,t,e,mode,q=self
        assert natural(depths(q))==q
        if mode in ('head','split'):
            pr=head(q,a,b)
            assert pr and pr.result==p and pr.verify(q,k)
        else:
            assert erase_gap(q[:e+1],a,b)==p[:e]
        if mode not in ('cut','split'):
            plus=insert_sample(q[:e+1],a,b,t)
            im=tuple(range(1,a))+(b,)+tuple(range(b+2,len(plus)+1))
            assert covers(p[:e],plus,im)
        else:
            width=len(q)-a
            z=expand(q,k)
            upper=z
            for i in range(k,-1,-1):
                d=i*width
                if mode=='cut':
                    z=erase_gap(z,a+d,b+d)
                    assert z
                upper=insert_sample(upper,a+d,b+d,t)
            if mode=='split':
                z=expand(p,k)
            assert z==expand(p,k)
            im=list(range(1,a))
            for i in range(k+1):
                pos=b+i*(width+b-a)
                im.extend((pos,*range(pos+2,pos+width)))
            assert covers(z,upper,im),(z,upper,im)
        return True


def build(p: Row,a:int,b:int,t:int,e:int):
    mid=(a,)*t+p[a-1][t:]
    return p[:b-1]+(mid,)+tuple(tuple(b if y==a and j<=e else y+int(y>=b)
                                      for y in c) for j,c in enumerate(p[b-1:],b))


def gates(p: Row):
    n=len(p)
    if n<4 or len(p[0])<3:
        return
    h=len(p[0])
    for a in range(1,n-2):
        d=0
        for b in range(a+2,n+1):
            d=max(d,max((j for j,y in enumerate(p[b-2],1) if y==a),default=0))
            if d>=h-1 or p[b-2][0]<a or p[b-1][0]<a:
                break
            if not d or p[b-1][d]!=a:
                continue
            if any(a<y<b for c in p[b-1:] for y in c):
                continue
            last=max(i for i in range(b,n+1) if a in p[i-1])
            for t in range(d+1,min(h,p[b-1].count(a)+1)):
                if a in p[last-1][t:]:
                    modes=[('high',n)]
                else:
                    modes=[]
                    e=max((i for i in range(b,n+1) if a in p[i-1][t:]),default=0)
                    if e and not any(b<=y<=e or y==a and j>t+1
                                     for c in p[e:] for j,y in enumerate(c,1)):
                        modes.append(('later',e))
                    if (last==n and p[-1].count(a)==1 and p[-1][control(p[-1])-1]==a
                            and e and not any(a in c for c in p[e:-1])):
                        modes.append(('cut',n-1))
                    if not modes and p[b-1][t]==a:
                        modes.append(('head',n))
                    if (last==n and 1<control(p[-1])<=t+1 and p[-1][control(p[-1])-1]==a
                            and p[-1][0]>=b and p[b-1][t]==a):
                        modes.append(('split',n))
                for mode,stop in modes:
                    q=build(p,a,b,t,stop)
                    if mode=='split':
                        j=control(p[-1])-1
                        q=q[:-1]+(q[-1][:j]+(a,)+q[-1][j+1:],)
                    if natural(depths(q))!=q:
                        continue
                    if mode in ('head','split') and not head(q,a,b):
                        continue
                    yield Gate(a,b,t,stop,mode,q)
