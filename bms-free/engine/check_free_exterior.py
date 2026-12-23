"""Check disconnection at actual seams, then compare with earlier answers."""
from random import Random
from collections import Counter
from free_bms import tables,expand,control,fmt,parse
from free_solver import simple_red
import free_exterior as e
from check_free_split import answer
from parents import standard


def check(p,b,d,deep):
    d['inputs']+=1
    h=len(p[0])
    z=e.cut(p,b)
    if h==2 and not any(1<a<b for c in p[b-1:] for a in c):
        assert (z.kinds if z else None)==e.types(p,b),p
        d['two']=d['two']+1
    if not z:
        return
    q,t=z
    d['cuts']+=1
    if deep and control(q[-1]):
        m=control(q[-1])
        u=q[-1][m-1]
        for k in range(1,4):
            y=e.cut(expand(p,k),b)
            assert y and y.body==expand(q,k),(p,b,k,z,y)
            tag=t[:-1]+((t[-1] if m>1 else t[u-1],)+t[u:-1])*k
            assert all(a<=c for a,c in zip(y.kinds,tag))
            d['terms']+=1
    if not deep and not any(1 in c[1:] for c in p[b-1:]):
        return
    if h>2 and not deep and len(p)>4:
        return
    if not (v:=e.value(p,b,answer,simple_red)):
        return
    n,x=v
    assert standard(n) and (not x or standard(x) and x<=n)
    d['applicable']+=1
    if any('G' in c for c in t):
        d['G']+=1
    if a:=answer(p):
        assert a==n,(fmt(p),b,fmt(q),t,fmt(n),fmt(a))
        d['old']+=1
        if x and (r:=simple_red(p,a)):
            assert x==r,(fmt(p),b,x,r)
            d['red']+=1
    if deep:
        for k in range(2 if control(p[-1]) else 1):
            if (r:=answer(expand(p,k))):
                assert r<n,(p,b,v,k,r)
                d['lower']+=1


if __name__=='__main__':
    e.routes=lambda *args:()
    d=Counter()
    for h,n in ((2,5),(3,4),(4,3)):
        for i,p in enumerate(tables(h,n)):
            check(p,2,d,h==2 or i%9==0)
        print((h,n),d,flush=True)
    r=Random(8813)
    for i in range(2100):
        h=r.choice([2,2,3,4])
        b=r.randint(2,4)
        p=tuple(tuple(r.randrange(j) for _ in range(h)) for j in range(1,b))
        for j in range(b,b+r.randint(2,6)):
            p+=(tuple(r.choice([0,0,0,1]+list(range(b,j))) for _ in range(h)),)
        check(p,b,d,i%6==0)
    print('OK',d)
