"""Two extensions of the shadow equality to forests of siblings.

All entries are absolute parent addresses. See ordinary-forest.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, expand, chain, covers, natural, depths, lower
from ordinary_copies import relative
from ordinary_shadow import shadow,insert
from ordinary_siblings import reaches
from ordinary_repeat import repeat
from ordinary_order import violations


def final(p:Row,v:int):
    return next((i for i in range(len(p),v,-1) if v in p[i-1]),None)


class Forest(NamedTuple):
    a:int
    v:int
    d:int
    at:int
    mode:str
    gate:Row
    result:Row

    def verify(self,p:Row,k=2):
        a,v,d,c,mode,g,q=self
        assert covers(q,p,tuple(range(1,a))+tuple(range(v,len(p)+1)))
        assert lower(g)==p[:v] and 0<d<len(p[0])
        m=control(p[-1])
        if mode=='high':
            y=shadow(p[:c],a,v,d)
            assert y and y.result==q[:c-v+a] and y.check(p[:c],k)
            z=expand(p,k)
            b=final(z,v)
            assert b and b>=c
            t=shadow(z[:b],a,v,d)
            assert t and t.result==expand(q,k)[:b-v+a]
            assert t.result+relative(z[b:],v,a)==expand(q,k)
            assert z[b-1][control(z[b-1])-1]==v and control(z[b-1])>d+1
            return True
        assert mode=='last' and p[-1][m-1]>=c
        # Directly take the final subtree of q. No edge points at a preceding sibling.
        i=c-v+a
        r=q[:a]+relative(q[i-1:],i,a+1)
        l=max(k,len(g),1)
        t=expand(r,l)
        z=expand(q,l)
        assert reaches(r,g,verify=True) and (t==g or reaches(t,g,verify=True))
        assert z==q[:i-1]+relative(t[a:],a+1,i)
        if m==1 and p[-1][0]==c:
            hi=expand(q,2*l+1)
        else:
            hi=repeat(expand(q,l+1),i,len(z))
        assert hi[:len(z)+len(t)-a]==insert(z,t,a)
        u=insert(z,g,a)
        goal=expand(p,l)
        target=insert(z,goal,a)
        assert expand(u,1,limit=len(target))==target
        assert covers(goal,target,tuple(range(1,a+1))+tuple(range(len(z)+1,len(target)+1)))
        return True


def forests(p:Row):
    if len(p)<4:return
    h=len(p[0])
    m=control(p[-1])
    if not m:return
    cut=p[-1][m-1]
    for d,a,v in violations(p,check=False):
        if not d or v==len(p) or p[a-1][d:]!=p[v-1][d:]:continue
        if a not in chain(p,v,d-1) or any(c[0]<v or any(a<=y<v for y in c)
                                         for c in p[v:]):continue
        q=p[:a]+relative(p[v:],v,a)
        if natural(depths(q))!=q:continue
        g=p[:v-1]+(p[v-1][:d]+(a,)+(0,)*(h-d-1),)
        c=max(i for i in range(v+1,len(p)+1) if p[i-1][0]==v)
        if v+1<c<=cut:
            i=c-v+a
            r=q[:a]+relative(q[i-1:],i,a+1)
            if reaches(r,g):
                yield Forest(a,v,d,c,'last',g,q)
                continue
        z=final(p,v)
        if z==len(p) or any(0<y<v for c in p[v:] for y in c):continue
        s=control(p[z-1])
        if s>d+1 and p[z-1][s-1]==v and reaches(q[:z-v+a],g):
            yield Forest(a,v,d,z,'high',g,q)
