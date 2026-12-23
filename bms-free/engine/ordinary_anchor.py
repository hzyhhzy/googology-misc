"""Eliminate an initial low attachment using a relative normal form.

Absolute parent addresses.  A proof for each external prefix depends on
a strictly shorter relative problem, and a witness in just one finite copy.
See ordinary-anchor.zh-CN.md.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, control, chain, covers, depths, expand, natural, validate
from ordinary_copies import relative
from ordinary_pump import cut


def subtree(p: Row,v:int):
    if v<=1 or v>=len(p) or any(c[0]<v or any(0<y<v for y in c) for c in p[v:]):
        return None
    return ((0,)*len(p[0]),)+relative(p[v:],v,1)


class Anchor(NamedTuple):
    v:int
    source:Row
    result:Row
    copies:int
    image:tuple[int,...]

    def check(self,p: Row):
        v,r,q,l,im=self
        if r!=subtree(p,v) or len(im)!=v or not q or l<2:
            return False
        d=control(p[v-1])
        if not 0<d<len(p[0]) or d!=1 and r!=q:
            return False
        if not cut(q) or cut(q)==1 and control(q[-1])<=d:
            return False
        if im[-1]<=len(expand(q,1)):
            return False
        t=expand(q,l)
        return (covers(p[:v],t,im) and 1 in chain(t,im[-1],d)
                and natural(depths(q))==q and all(c[0] for c in q[1:]))

    def verify(self,p: Row,k=2):
        v,r,q,l,im=self
        assert self.check(p)
        h=len(p[0]);d=control(p[v-1])
        z=p[:v]+relative(q[1:],1,v)
        validate(z)
        assert covers(q,z,tuple(range(v,len(z)+1)))
        x=expand(q,l)
        b=len(expand(q,1))
        step=k*(len(q)-cut(q))
        big=expand(q,l+k)
        f=tuple(range(1,b+1))+tuple(range(b+step+1,len(big)+1))
        assert covers(x,big,f)
        pos=tuple(f[y-1] for y in im)
        e=pos[-1]
        gate=big[e-1][:d]+(1,)+(0,)*(h-d-1)
        g=big[:e-1]+(gate,)
        assert covers(g,big,range(1,e+1))
        u=expand(g,1,limit=e+len(expand(q,k))-1)
        assert covers(expand(z,k),u,pos+tuple(range(e+1,len(u)+1)))
        return True


def anchors(p: Row,scalar,*,budget=120):
    n=len(p)
    if n<4:return
    h=len(p[0])
    for v in range(2,n-1):
        d=control(p[v-1])
        if not 0<d<h:continue
        r=subtree(p,v)
        if not r:continue
        q=scalar(r) if d==1 else r
        if not q or not cut(q) or cut(q)==1 and control(q[-1])<=d:continue
        l=2+(v-1)//(len(q)-cut(q))
        t=expand(q,l)
        # Prefer placements in the last copies, leaving the entire first
        # period available as a template.
        left=budget
        im=[0]*(v+1)
        def more(i,top):
            nonlocal left
            if not i:
                w=Anchor(v,r,q,l,tuple(im[1:]))
                if w.check(p):return w
                return
            for e in range(top,i-1,-1):
                if left<=0:return
                left-=1
                if i==v and (e<=len(expand(q,1)) or 1 not in chain(t,e,d)):
                    continue
                if any(e not in chain(t,im[z],j) for z in range(i+1,v+1)
                       for j,y in enumerate(p[z-1]) if y==i):
                    continue
                im[i]=e
                w=more(i-1,e-1)
                if w:return w
        w=more(v,len(t))
        if w:yield w
