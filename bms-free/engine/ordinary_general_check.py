"""Replay the comparisons behind ordinary_general for a chosen term index.

This is a check on the implementation.  The proofs quantify over the index.
Uses absolute parent addresses throughout, including for intermediate marked
tables that are used only in comparisons.
"""
from __future__ import annotations
from parents import (Row, control, chain, lower, standard, expand, covers, seek,
                     depths, natural, validate)
from ordinary_critical import Critical, upto, moved
from ordinary_critical import step as critical_step
from ordinary_copies import relative
from ordinary_siblings import reaches
from ordinary_order import canonical
from ordinary_general import Move, step, external


def check_transfer(p:Row,z:Move,k:int,*,fixed=False):
    """Build the copied or lowered witness, and check the forward embedding."""
    x,c,g,a,s,v,b,cap,seam,active,sp,q,out=z
    r=p
    if sp:
        assert sp.verify(p,k)
        r=sp.result
        v+=1
        x+=1
        b=a+1
    witness=lower(r[:x]) if seam else r[:x]
    if fixed and v<x:
        assert not sp and not seam
        witness=r[:x-1]+(external(r,x,c,a),)
    if witness!=r[:x]:
        assert active and len(witness)==x and witness[-1][0]>=b
        assert reaches(r[:x],witness,verify=True)
    elif active:
        assert x<len(r) and r[x][0]>=b
    if v==x:
        assert covers(q,witness,upto(a-1)+(v,))
    else:
        im=upto(a-1)+tuple(range(v,x+1))
        if cap or seam:
            m=control(q[-1])
            assert 2<=m<s and q[-1][m-1]==a
            assert a in chain(witness,x,m-1)
            weak=witness[:-1]+(witness[-1][:m-1]+(a,)+(0,)*(len(c)-m),)
            assert covers(weak,witness,upto(x))
            assert covers(q[:-1],weak[:-1],im[:-1])
            for j,y in enumerate(q[-1][:m-1]):
                assert not y or im[y-1] in chain(weak,x,j)
            im=upto(a-1)+tuple(v+i*(x-a)+j for i in range(k+1)
                               for j in range(x-v))
            assert covers(expand(q,k),expand(weak,k),im)
        else:
            assert covers(q,witness,im)
    start=b if active else x+1
    assert all(y<=a or y>=start for col in r[start-1:] for y in col)
    assert all(a not in col[s:] for col in r[start-1:])
    assert out==q+relative(r[start-1:],start,len(q)+1)
    if active:
        assert r[:b-1]==g[:b-1] and b<=len(g)
        assert reaches(q,r[:b-1],verify=True)


def pad_head(p,z,k):
    """Closed case, possibly many same-column T steps at the front."""
    x,c,g,a,s,_,b,_,_,_,_,q,_=z
    w=len(g)-a
    d=(x-a)//w
    m=control(q[-1])
    u=q[-1][m-1]
    assert u<a and s<m
    d0=p[:a-1]
    q0=d0+(p[a-1][:s]+c[s:],)
    assert lower(q0)==p[:a] and seek(d0,q[-1],q0[-1]) is not None
    size=max(1,len(g))
    ref=expand(q0,size+1)
    assert ref==g or reaches(ref,g,verify=True)
    current=expand(q,(k+1)*(size+2))
    target=expand(p,k)
    for i in range(k+1):
        off=i*(x-u)
        pos=a+off
        first=target[:pos-1]
        term=first+relative(q[a-1:],u,u+off)
        n=(k-i)*(size+2)
        assert current==expand(term,n+size+2)
        prefix=expand(term,n+1)
        saved=len(prefix)+1
        f=moved(u,a-1,off)
        assert covers(d0,first,f)
        def pad(col):
            return (pos,)*s+tuple(f[y-1] if y else 0 for y in col[s:])
        anchor=pad(p[a-1])
        if q==q0:
            large=current
            im=tuple(range(saved,saved+len(ref)-a+1))
        else:
            # A run with fixed low rows can be shifted to the new prefix.
            cur=lower(q)[-1]
            assert seek(d0,cur,q0[-1]) is not None
            assert covers(prefix+(pad(cur),),current,upto(saved))
            while cur!=q0[-1]:
                assert control(cur)>s
                upper=lower(prefix+(pad(cur),))
                cur=lower(d0+(cur,))[-1]
                assert covers(prefix+(pad(cur),),upper,upto(saved))
            large=expand(prefix+(pad(cur),),size+1)
            r=control(cur)
            j=cur[r-1]
            span=saved-f[j-1]
            im=tuple(f[y-1]+span*i0 for i0 in range(1,size+2)
                     for y in range(j,a))
        small=prefix+(anchor,)+relative(relative(ref[a:],u,u+off),pos,saved)
        assert covers(small,large,upto(saved-1)+im)
        assert covers(ref,small,f+tuple(range(saved,len(small)+1)))
        segment=relative(relative(g[a:],u,u+off),pos,saved)
        raised=prefix+(anchor,)+segment
        weak=raised[:-1]+(raised[-1][:s-1]+(pos,)+raised[-1][s:],)
        assert covers(weak,raised,upto(len(weak)))
        ext=expand(weak,d)
        stride=len(weak)-pos
        im=upto(pos-1)+tuple(saved+j*stride+l for j in range(d) for l in range(w))
        last=pos+d*stride
        if i<k:
            nextpos=pos+x-u
            small=target[:nextpos-1]+relative(q[a-1:],u,u+off+x-u)
            current=expand(small,n)
        else:
            current=target
        im+=tuple(range(last,last+len(current)-len(im)))
        assert covers(current,ext,im),(p,z,k,i,current,ext,im)


def verify(p:Row,z:Move,k=1,*,fixed=False):
    assert k>=0 and z==step(p,fixed=fixed)
    x,c,g,a,s,v,b,cap,seam,active,sp,q,out=z
    assert natural(depths(p))==p and natural(depths(out))==out
    assert out>p and canonical(p[:x-1]) and not canonical(p[:x])
    assert seek(p[:x-1],p[x-1],c) is not None
    crit=critical_step(p[:x-1]+(c,))
    assert crit and crit.gate==g and crit.s==s and crit.a==a
    w=len(g)-a
    d,t=divmod(v-a,w)
    assert d>0 and not t
    if s==1:
        start=p[:a-1]+relative(p[v-1:x],v,a)
        assert start>=g and reaches(start,p[:a+w-1],verify=True)
        assert p[v-1][0]==p[a-1][0]
        assert all(col[0]>=v for col in p[v:x])
        return True
    assert canonical(g) and natural(depths(q))==q
    assert q==g or reaches(q,g,verify=True)
    check_transfer(p,z,k,fixed=fixed)
    if not active:
        if v==x:pad_head(p[:x],z,k)
        elif q==g:assert expand(p[:x],k)==expand(q,k+d)
        else:
            witness=Critical(g,s,a,w,d,x-v,z.kind,q)
            witness._body(p[:x],k)
    return True
