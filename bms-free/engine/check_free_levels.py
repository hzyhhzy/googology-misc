"""Check finite and repeated exterior high cuts, comparing against the marked cases."""
from collections import Counter
from random import Random
from arithmetic import times
from free_bms import tables,parse,fmt,control,expand
from free_levels import through,period,increment,solve,ONE
from free_solver import simple_red
from free_fan import o
import free_levels
from check_free_split import answer


def check(p,b,d,deep):
    d['inputs']+=1
    if not increment(p,b):
        return
    a=p[:b-1]
    n=answer(a)
    if not n or not (x:=simple_red(a,n)):
        return
    v=solve(p,b,n,x)
    d['loops' if period(p,b) else 'finite']+=1
    if n!=x:
        d['mixed-prefix']+=1
    if deep or len(p)<=6:
        if q:=answer(p):
            assert q==v.n,(fmt(p),b,fmt(q),fmt(v.n))
            d['old']+=1
            if r:=simple_red(p,q):
                assert r==v.x,(fmt(p),b,fmt(r),fmt(v.x))
                d['red']+=1
    old=()
    if deep or period(p,b):
        for j in range(4):
            q=expand(p,j)
            z=solve(q,b,n,x)
            if z:
                assert old<z.n<v.n and z.x<v.x,(fmt(p),b,fmt(q),z,v)
                old=z.n
                d['internal']+=1
            if deep and j<3 and (y:=answer(q)):
                assert y<v.n and (z is None or z.n==y),(fmt(p),b,fmt(q),fmt(y),v,z)
                d['rank']+=1


def generated(r):
    a=r.choice(['00','00 01','00 11','00 11 21','00 01 22','00 01 22 11','00 11 22'])
    p=parse(a)
    b=len(p)+1
    if r.randrange(3):
        c=r.randrange(2)
        w=((c,0),(b,b),(b,1))
        if not c:
            w+=((1,b),)
    else:
        w=r.choice([((0,1),(b,b),(1,1)),((1,1),),((1,0),(1,1))])
    for _ in range(r.randrange(5)):
        w+=(r.choice([(0,1),(1,1),(1,0),(0,0),(b,1)]+[(1,b)]*(w[0][1]==0)),)
    p+=w
    if r.randrange(2):
        p+=((b,1),)
    else:
        if r.randrange(2):
            p+=((b,b+2),) if w[1:3]==((b,b),(b,1)) and w[0][1]==0 else ((b,1),)
        else:
            k=len(p)+1
            p+=((b,1),(k,0))
    return p,b


if __name__=='__main__':
    free_levels.solve=lambda *a,**kw:None
    d=Counter()
    for p in tables(2,5):
        check(p,2,d,True)
    print('small',d,flush=True)
    r=Random(1243)
    for i in range(2100):
        p,b=generated(r)
        check(p,b,d,i%13==0)
    print('OK',d)
