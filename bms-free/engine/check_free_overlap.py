"""Construct the two comparison maps including the small-index cases."""
from collections import Counter
from random import Random
from free_bms import tables,marked
from check_free_split import answer,check_image
from free_overlap import *
import free_overlap as F


def check(p,d,deep):
    d['inputs']+=1
    for s,high in choices(p):
        rep=project(p,s,high)
        validate(rep.result)
        d['accepted']+=1
        m=control(p[-1])
        low=not m or p[-1][m-1] not in high
        for k in range(4):
            check_image(p,rep,lambda j:term(p,s,high,j),k,d,low)
        d[m,low]+=1
        if deep and (a:=answer(p)) and (b:=answer(rep.result)):
            assert a==tuple(c+(0,)*(len(p[0])-len(c)) for c in b),(p,s,high,fmt(rep.result),fmt(a),fmt(b))
            d['matched']+=1


def gen(r):
    h=r.randrange(3,8)
    n=r.randrange(3,12)
    s=r.randrange(2,h)
    lo=[0]
    hi=[0]
    p=[]
    for i in range(1,n+1):
        upper=r.randrange(2)
        c=tuple(r.choice((lo if v<s else hi if v>s or upper else lo+hi)) for v in range(1,h+1))
        if r.randrange(3)==0:
            c=c[:s]+(0,)*(h-s)
        p.append(c)
        (hi if upper else lo).append(i)
    return tuple(p)


if __name__=='__main__':
    F.options=lambda p:()
    d=Counter()
    assert not marked(parse("000 111 333"))
    for h,n in ((3,3),(3,4),(4,3),(5,3)):
        for p in tables(h,n):
            check(p,d,True)
        print(h,n,d,flush=True)
    r=Random(48825)
    for _ in range(15000):
        check(gen(r),d,False)
    print('OK',d)
