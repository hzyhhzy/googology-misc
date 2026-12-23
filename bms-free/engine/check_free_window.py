"""Prefix boxes that keep all later users of the left endpoint."""
from collections import Counter
from random import Random
from free_bms import tables,expand,control,validate,fmt
from free_box import window,windows
from check_free_split import answer
import free_solver


def check(p,d,verify):
    d['inputs']+=1
    for a,b,j in windows(p):
        q=window(p,a,b,j)
        validate(q)
        d['used']+=1
        d['long']+=b>a
        if verify:
            if (n:=answer(p)) and (m:=answer(q)):
                assert n==m,(fmt(p),fmt(q),a,b,j,n,m)
                d['ranks']+=1
        for k in range(4):
            v=expand(p,k)
            r=control(p[-1])
            u=p[-1][r-1] if r else 0
            if 0<u<=a:
                for h in range(k,0,-1):
                    off=(len(p)-u)*h
                    v=window(v,a+off,b+off,j+off)
                if u==a and k and r>1:
                    d['reset']+=1
            v=window(v,a,b,j)
            assert v==expand(q,k),(p,a,b,j,k,v,q)
            d['terms']+=1


if __name__=='__main__':
    if hasattr(free_solver,'windows'):
        free_solver.windows=lambda p:()
    d=Counter()
    for h,n in ((2,5),(3,4),(4,3)):
        for i,p in enumerate(tables(h,n)):
            check(p,d,h==2 or i%3==0)
        print(h,d,flush=True)
    r=Random(13545)
    for i in range(5500):
        h=r.randint(2,6)
        a=r.randint(1,5)
        b=r.randint(a,a+4)
        j=r.randint(b+1,b+4)
        p=tuple(tuple(r.randrange(t) for _ in range(h)) for t in range(1,b+1))
        for t in range(b+1,j+1):
            ok=list(range(a))+list(range(b+1,t))
            p+=(tuple(r.choice(ok) for _ in range(h-1))+(a if t==j or r.randrange(2) else r.choice(ok),),)
        for t in range(j+1,j+1+r.randint(1,4)):
            ok=list(range(a+1))+list(range(j+1,t))
            p+=(tuple(r.choice(ok) for _ in range(h-1))+(a if t==j+1 else r.choice(ok),),)
        check(p,d,i%18==0 and h==2 and len(p)<10)
    print('OK',d)
