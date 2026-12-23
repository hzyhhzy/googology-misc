"""Finite witnesses for the three cases in the isolated interval theorem."""
from collections import Counter
from random import Random
from free_box import Box,ranges
from free_bms import *
from free_peak import peak,normalize as pk
from free_unary import unary
from marked_fast import solve


def direct(p,q,f):
    assert len(f)==len(p)+1 and f[0]==0 and f[-1]<=len(q)
    for i,c in enumerate(p,1):
        assert f[i-1]<f[i]
        assert all(not t or q[f[i]-1][r]==f[t] for r,t in enumerate(c)),(i,p,q,f)


def apply_from_right(p,a,b,d,k):
    for j in range(k,-1,-1):
        box=Box(p,a+j*d,b+j*d)
        assert box.valid(),box
        p=box.result()
        validate(p)
    return p


def check(box,k,stats):
    p,a,b=box.p,box.a,box.b
    q=box.result()
    validate(q)
    n=len(p)
    c=p[-1]
    m=control(c)
    u=c[m-1] if m else n
    x,y=expand(p,k),expand(q,k)
    if u>b:
        stats['internal']+=1
        assert Box(x,a,b).result()==y
    elif u<a:
        stats['left']+=1
        assert apply_from_right(x,a,b,n-u,k)==y
    else:
        assert u==a and c[-1]==a
        d=n-a
        if Box(p[:-1],a,b).valid():
            stats['repeat']+=1
            s=apply_from_right(x,a,b,d,k)
            t=apply_from_right(expand(p,k+1),a,b,d,k+1)
            assert s==y[:len(s)] and y==t[:len(y)]
        else:
            stats['last']+=1
            direct(x,y,list(range(b+1)) + [i+1+(i-b-1)//d for i in range(b+1,len(x)+1)])
            big=expand(p,2*k+2)
            f=list(range(b+1))
            for j in range(k+1):
                old=b+2*j*d
                f.append(old+1)
                f.extend(range(old+d+1,old+2*d+1))
            direct(y,big,f)


def random_box(rng):
    h=rng.randint(2,7)
    n=rng.randint(3,12)
    a,b=sorted(rng.choices(range(1,n),k=2))
    witness=rng.randrange(b,n)
    p=[]
    for i in range(1,n+1):
        choices=list(range(i)) if i<=b else list(range(a))+list(range(b+1,i))
        low=tuple(rng.choice(choices) for _ in range(h-1))
        top=rng.choice(choices+([a]*3 if i>b else [])) if i!=witness+1 else a
        p.append(low+(top,))
    return Box(tuple(p),a,b)


def known(p):
    if unary(p) or peak(p):
        return pk(p)
    if marked(p):
        return solve(p).answer


if __name__=='__main__':
    stats=Counter()
    agree=0
    for h,n in [(2,4),(2,5),(3,4)]:
        for p in tables(h,n):
            for a,b in ranges(p):
                box=Box(p,a,b)
                for k in (0,1,2):
                    check(box,k,stats)
                if (x:=known(p)) and (y:=known(box.result())):
                    assert x==y,(box,box.result(),x,y)
                    agree+=1
        print(h,n,stats,agree,flush=True)
    rng=Random(4580)
    for _ in range(10000):
        check(random_box(rng),rng.randrange(6),stats)
    print('OK',stats,'terms',sum(stats.values()),'rank comparisons',agree)
