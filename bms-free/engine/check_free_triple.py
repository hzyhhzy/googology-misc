"""Check the physical intermediate tables, nested cuts, and old rank calculations."""
from collections import Counter
from random import Random
from free_bms import tables
from free_triple import *
from free_solver import normalize,simple_red
import free_triple as F


@lru_cache(4096)
def old(p):
    if z:=normalize(p,budget=0):
        return z.answer


def unroll(p,z,d,k):
    t=tblock(z.u,z.k-1)
    base=ONE+t if z.b==1 else p[:z.b-1]
    r=k+(z.b>1)
    a=serial(base,t,r)
    b=separate(base,t,r)
    starts=[1]+[len(base)+1+i*(1+len(t)) for i in range(r)]
    w=a
    for i in range(r,0,-1):
        w=box2(w,starts[i-1],starts[i]-1)
        assert w,(fmt(a),starts,i)
        validate(w)
        d['boxes']+=1
    assert w==b,(fmt(w),fmt(b))
    q=expand(p,k)
    step=len(p)-z.b
    for j in range(k,-1,-1):
        s0=z.b+j*step
        # Protect W before turning the leftmost remaining J.
        for l in range(s0+step-z.k,s0,-1):
            if q[l-1][2]==s0:
                q=turn_at(q,l)
                assert q
                d['inner']+=1
        q=protect(q,s0)
        assert q
    assert q==a,(fmt(p),k,fmt(q),fmt(a))
    d['unroll']+=1
    return a,b


def test(p,d,deep):
    d['inputs']+=1
    for (y,x),z in routes(p,old,simple_red):
        assert standard(y)
        d['finite' if z.k else 'limit']+=1
        if z.b>1:
            d['passive']+=1
        if deep or len(p)<6:
            if v:=old(p):
                assert y==v,(fmt(p),fmt(y),fmt(v),z)
                d['old']+=1
                if w:=simple_red(p,v):
                    assert x==w,(fmt(p),fmt(x),fmt(w),z)
                    d['old-red']+=1
        last=()
        for k in ((0,1,2,3) if deep else (2,)):
            q=expand(p,k)
            pair=unroll(p,z,d,k) if z.k else ()
            if deep and len(q)<=7:
                values={v for s in (q,)+pair if len(s)<=10 and (v:=old(s))}
                assert len(values)<=1,(fmt(p),k,values)
                if values:
                    v=values.pop()
                    assert last<v<y,(fmt(p),k,fmt(v),fmt(y))
                    d['terms']+=1
                    last=v
            if not z.k:
                for (v,h),w in routes(q,old,simple_red):
                    assert v<y and h==x
                    d['cofinal']+=1


def generated(r):
    w=r.choice([(G,),(K,),(G,K),(K,G),(K,K),(G,(2,2,2)),(G,(2,1,0)),(G,(1,0,0))])
    if r.randrange(2):
        p=ONE+w
        b=1
    else:
        a=r.choice([ONE,ONE+(H,),ONE+(G,),ONE+(K,),ONE+(H,G),ONE+(O,K),ONE+(O,(2,2,0))])
        p=join(a,vblock(w,0))
        b=len(a)+1
    m=r.randrange(1,5)
    p+=((0,b,b),)*m
    if r.randrange(3)==0:
        p+=((0,b,len(p)),)
    return p


if __name__=='__main__':
    F.routes=lambda *args:()
    d=Counter()
    for h,n in ((3,3),(3,4)):
        for p in tables(h,n):
            test(p,d,True)
    print('small',d,flush=True)
    r=Random(87344)
    for j in range(1800):
        test(generated(r),d,j%41==0)
    print("OK",d)
