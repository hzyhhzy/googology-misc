"""Local commutation and ordinal checks for the private last link."""
from collections import Counter
from random import Random
from free_bms import validate,expand,fmt,tables,control
from free_adjacent import possible,replace,lower,cap
from free_solver import normalize


def check(p,d,deep):
    d['inputs']+=1
    z=possible(p)
    if a:=cap(p):
        d['limit']+=1
        for k in (1,2,3,7):
            assert lower(expand(p,k)),(fmt(p),k)
        if deep and (v:=normalize(p,budget=0)):
            assert a==v.answer,(fmt(p),a,v)
            d['limit-old']+=1
    if not z:
        return
    d['sites']+=len(z)
    w=replace(p)
    validate(w)
    if deep and (v:=normalize(p,budget=0)) and (r:=normalize(w,budget=0)):
        assert v.answer==r.answer,(fmt(p),fmt(w),v,r)
        d['rank']+=1
    for i in z:
        a=replace(p,{i})
        for k in (0,1,2,4):
            b=expand(a,k)
            if i==len(p):
                x=expand(p,k+2)
                assert x[:i]==b[:i]
                for j,c in enumerate(x[i:],i):
                    assert c==tuple(j if t==i-1 else t for t in p[-1][:-1])+(0,)
                    assert b[j]==(j,)+(0,)*(len(c)-1)
                d['terminal']+=1
            else:
                x=expand(p,k)
                m=control(p[-1])
                u=p[-1][m-1] if m else len(p)
                stride=len(p)-u
                slots={i+j*stride for j in range(k+1 if i>u else 1)}
                assert slots<=possible(x) and replace(x,slots)==b,(p,i,k,x,a,b,slots)
                d['suffix']+=1


if __name__=='__main__':
    d=Counter()
    for h,n in ((3,3),(3,4),(4,3)):
        for p in tables(h,n):
            check(p,d,True)
    print('small',d,flush=True)
    r=Random(6543)
    for j in range(8400):
        h=r.randrange(3,8)
        n=r.randrange(2,12)
        i=r.randrange(2,n+1)
        m=r.randrange(2,h)
        p=[tuple(r.choice([t for t in range(u) if t!=i]) if r.randrange(2) else 0
                 for _ in range(h)) for u in range(1,n+1)]
        p[i-2]=p[i-2][:-1]+(0,)
        p[i-1]=tuple(r.randrange(i-1) for _ in range(m-1))+(i-1,)+(0,)*(h-m-1)+(i-1,)
        check(tuple(p),d,j%20==0 and n<=5)
    print('OK',d)
