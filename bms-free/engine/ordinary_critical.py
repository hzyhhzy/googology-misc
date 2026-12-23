"""First nonstandard one-column raise over a standard table.

Absolute ordinary parent addresses. See ordinary-critical.zh-CN.md. The
normalization loop strictly shortens the table, using its last real generation
step instead of enumerating expansions. Verification regenerates the two
comparisons at any supplied index, including the case of several periods.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row,control,lower,standard,compressed_path,expand,covers,
                     natural,depths)
from ordinary_siblings import reaches
from ordinary_repeat import repeat
from ordinary_copies import relative
from ordinary_shadow import insert


def upto(a):return tuple(range(1,a+1))


def moved(start,a,off):
    return upto(start-1)+tuple(range(start+off,a+off+1))


def project(p:Row,a:int,w:int):
    """Return (phase,number of complete periods,contracted table)."""
    n=len(p)
    d,t=divmod(n-a,w)
    m=control(p[-1])
    v=a+d*w
    x=p[-1]
    if not t:
        # The caller handles exact unrolling separately.
        b=x[m-1]
        assert b<a
        q=p[:a-1]+(p[a-1][:m-1]+x[m-1:],)
    else:
        q=p[:a+t-1]+(tuple(y-d*w if y>=v else y for y in x),)
    return t,d,q


class Critical(NamedTuple):
    gate:Row
    s:int
    a:int
    w:int
    d:int
    phase:int
    kind:str
    result:Row

    def verify(self,p:Row,k=2):
        assert k>=0 and self==step(p)
        g,s,a,w,d,t,kind,q=self
        assert natural(depths(p))==p and natural(depths(q))==q
        assert standard(g)
        assert lower(p)==expand(g,d+1,limit=len(p))
        assert lower(q)==lower(p)[:len(q)]
        assert control(p[-1])==control(q[-1])
        if kind=='unroll':
            assert expand(p,k)==expand(q,k+d-1)
            return True
        assert reaches(q,g,verify=True)
        if kind=='sibling':
            assert q[:a-1]==p[:a-1] and q[a-1][0]==p[a-1][0]
            assert reaches(q,p[:a+w-1],verify=True)
            # Transfer each skipped sibling to the right of the preceding ones.
            assert p==p[:a+d*w-1]+relative(q[a-1:],a,a+d*w)
            return True
        m=control(p[-1])
        if kind=='head':
            assert covers(q,p,upto(a-1)+(len(p),))
            self._head(p,k)
        else:
            if kind=='exception':
                gap=len(p)-a
                im=upto(a-1)+tuple(a+d*w+i*gap+j for i in range(k+1)
                                    for j in range(len(q)-a))
                assert covers(expand(q,k),expand(p,k),im)
            else:
                assert covers(q,p,upto(a-1)+tuple(range(a+d*w,len(p)+1)))
            self._body(p,k)
        return True

    def _body(self,p:Row,k:int):
        g,s,a,w,d,t,kind,q=self
        m=control(p[-1])
        u=p[-1][m-1]
        outer=u<=a
        h=max(i for i,c in enumerate(q,1) if i>a and c[0]==a)
        fixed=h-1
        size=max(1,k,len(g))
        ref=expand(q,size)
        assert ref==g or reaches(ref,g,verify=True)
        n0=2*k+1+size if outer else size+1
        current=expand(q,n0)
        target=expand(p,k)
        for i in range(k+1 if outer else 1):
            off=i*(len(p)-u)
            n=n0-2*i-1
            pos=a+off
            lim=fixed+off
            first=target[:pos]
            index=moved(min(a,u),a,off)
            assert covers(q[:a],first,index)
            term=first+relative(q[a:],min(u,a),min(u,a)+off)
            goal=first+relative(g[a:],min(u,a),min(u,a)+off)
            assert current==expand(term,n+1)
            z=expand(term,n)
            if m==1 and u-d*w==h:
                both=expand(q,2*n+1)
            else:
                both=repeat(current,h+off,len(z))
            im=index+tuple(range(pos+1,lim+1))+tuple(range(len(z)+1,len(z)+len(ref)-fixed+1))
            assert covers(ref,both,im)
            raised=insert(z,goal,lim)
            ext=expand(raised,d)
            stride=len(raised)-pos
            im=upto(pos-1)
            for j in range(d):
                start=pos+j*stride
                im+=tuple(range(start,start+h-a))
                im+=tuple(range(start+stride-(len(g)-h),start+stride))
            last=pos+d*stride
            if outer and i<k:
                nextpos=pos+len(p)-u
                small=target[:nextpos]+relative(q[a:],u,u+off+len(p)-u)
                current=expand(small,n-1)
            else:
                current=target
            im+=tuple(range(last,last+len(current)-len(im)))
            assert covers(current,ext,im),(p,self,k,i,current,ext,im)
        return True

    def _head(self,p:Row,k:int):
        g,s,a,w,d,t,kind,q=self
        m=control(p[-1])
        u=p[-1][m-1]
        assert u<a and s<m
        size=max(1,len(g))
        ref=expand(q,size+1)
        assert ref==g or reaches(ref,g,verify=True)
        current=expand(q,(k+1)*(size+2))
        target=expand(p,k)
        for i in range(k+1):
            off=i*(len(p)-u)
            pos=a+off
            first=target[:pos-1]
            term=first+relative(q[a-1:],u,u+off)
            n=(k-i)*(size+2)
            assert current==expand(term,n+size+2)
            r=expand(term,n+1)
            saved=len(r)+1
            im=moved(u,a-1,off)+tuple(range(saved,saved+len(ref)-a+1))
            assert covers(ref,current,im),(ref,current,im)
            segment=relative(relative(g[a:],u,u+off),pos,saved)
            raised=current[:saved]+segment
            weak=raised[:-1]+(raised[-1][:s-1]+(pos,)+raised[-1][s:],)
            assert covers(weak,raised,upto(len(weak)))
            ext=expand(weak,d)
            stride=len(weak)-pos
            im=upto(pos-1)+tuple(saved+j*stride+l for j in range(d) for l in range(w))
            last=pos+d*stride
            if i<k:
                nextpos=pos+len(p)-u
                small=target[:nextpos-1]+relative(q[a-1:],u,u+off+len(p)-u)
                current=expand(small,n)
            else:
                current=target
            im+=tuple(range(last,last+len(current)-len(im)))
            assert covers(current,ext,im),(p,self,k,i,current,ext,im)
        return True


def step(p:Row):
    if len(p)<2 or not control(p[-1]) or standard(p):return
    b=lower(p)
    steps=compressed_path(b)
    if not steps or natural(depths(p))!=p:return
    z=steps[-1]
    g=p[:z.width-1]+(z.final,)
    s=control(g[-1])
    a=g[-1][s-1]
    w=len(g)-a
    m=control(p[-1])
    d,t=divmod(len(p)-a,w)
    if not t and m==s:
        assert d>1
        return Critical(g,s,a,w,d,t,'unroll',g)
    assert t or m>s
    t,d,q=project(p,a,w)
    u=p[-1][m-1]
    kind=('sibling' if s==1 else 'head' if not t else 'exception' if u==a
          else 'outside' if u<a else 'inside')
    assert len(q)<len(p) and lower(q)==b[:len(q)]
    assert q>g and (s==1 or u<=a or u>=a+d*w)
    return Critical(g,s,a,w,d,t,kind,q)


def route(p:Row,*,check=False,k=2):
    path=[]
    while True:
        op=step(p)
        if not op:
            return tuple(path) if standard(p) else None
        if check:assert op.verify(p,k)
        path.append(op)
        p=op.result


def normalize(p:Row,*,check=False,k=2):
    path=route(p,check=check,k=k)
    if path is not None:return path[-1].result if path else p
