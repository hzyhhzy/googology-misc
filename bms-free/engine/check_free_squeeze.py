"""Independent checks of the two-row bounds, including general cuts."""
from collections import Counter
from random import Random
from sys import argv

from arithmetic import head,next_epsilon,log_head,times_power
from free_bms import tables,expand
from free_projection import projection
from free_solver import normalize,simple_red
from free_squeeze import sample
from free_squeeze import endpoint,ONE,tagged,opening,join


c=Counter()
rng=Random(478192)


def check(p,also=False):
    c["p"]+=1
    s=normalize(p,budget=0)
    t=normalize(p[:-1],budget=0)
    if not s or not t:return
    y=simple_red(p,s.answer)
    x=simple_red(p[:-1],t.answer)
    if not y or not x:return
    n=t.answer
    if also:
        b=rng.randrange(1,len(p))
        u=normalize(p[:b],budget=0)
        x0=simple_red(p[:b],u.answer) if u else None
        if x0:
            d=next_epsilon(y)
            z=join(opening(p,d),b,projection,total=True)
            if z is not None:
                assert s.answer<=times_power(u.answer,z),(p,b,d,z,s.answer)
                c["general-upper"]+=1
                if z>=d:c["large"]+=1
            dd=join(tagged(p,x0,False),b,projection)
            m=join(opening(p,x0),b,projection)
            if dd is not None:
                assert s.answer>=times_power(u.answer,dd),(p,b,x0,dd,s.answer)
                c["general-lower"]+=1
            if m is not None:
                assert y>=times_power(x0,m),(p,b,x0,m,y)
                c["red-lower"]+=1
    if y<=x:return
    c["active"]+=1
    t=endpoint(p,n,x,y,projection,x)
    assert s.answer>=t.low and (not t.high or s.answer<=t.high),(p,n,x,y,t,s)
    if t.high:c["bounded"]+=1
    if t.answer:c["exact"]+=1
    if t.low>times_power(n,t.w):c["helps"]+=1
    if p[-1]==(1,0):return
    prev=sample(p,ONE,projection)
    zmax=join(opening(p,y),len(p)-1,projection,total=True)
    for d in sorted({x,ONE,head(expand(y,1))}):
        if not d or d>=y or (not also and d!=x):continue
        a=sample(p,d,projection)
        for l,h in zip(prev[1:],a[1:]):
            if l is not None and h is not None:assert l<=h,(p,prev,a)
        if a.z is not None and zmax is not None:assert a.z<=zmax
        if a.c is not None:assert a.c<=t.w
        if a.d is not None:assert s.answer>=times_power(n,a.d),(p,n,x,y,a,t,s)
        if a.z is not None:
            assert all(head(v)==v and v<=a.z for v in a[1:] if v)
            c["sample"]+=1
        prev=a


if __name__=="__main__":
    for n in range(2,6 if "--full" in argv else 5):
        for j,p in enumerate(tables(2,n)):
            check(p,n<=4 or j%5==0)
        print(n,c,flush=True)
    for i in range(10000 if "--full" in argv else 700):
        p=tuple(tuple(rng.choices(range(i+1),k=2)) for i in range(rng.randrange(3,8)))
        check(p,i%4==0)
        if i%2000==1999:print(i+1,c,flush=True)
    print("OK",c)
