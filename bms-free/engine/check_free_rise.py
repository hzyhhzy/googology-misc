"""Verify both the marked upper covers and the cofinal lower subsequences."""
from collections import Counter
from itertools import product
from random import Random
from free_bms import tables,control,expand,marked
from free_cover import upper
from free_rise import encode,pattern,path,controller,solve
from free_rows import compress
from check_free_split import answer


def check(p,stats,*,deep=True,rng=None):
    z=upper(p)
    for _ in range(4 if rng else 1):
        assert z.check()
        for k in range(3):
            assert z.step(k).check()
            stats['simulation']+=1
        if not rng:
            break
        z=z.step(rng.randrange(3))
        if not z.source or len(z.source)>60:
            break
    if deep:
        a=answer(p)
        b=answer(upper(p).target)
        if a and b:
            assert a<=tuple(c+(0,)*(len(p[0])-2) for c in b),(p,a,b)
            stats['upper-rank']+=1


def period(p,stats):
    h=len(p[0])
    a=pattern(p)
    for k in range(4):
        t=expand(p,k)
        s=encode((a*(k+1))[:-1])
        assert upper(t).target==path(s)
        q=controller(a)
        if q:
            other=expand(q,k)
            assert other[:len(path(s))]==path(s)
        lift=path(s,h,keep=True)
        assert compress(lift)==path(s,h)
        src=path(a*(3*k+5),h,keep=True)
        # Greedily choose each low-only slot just before its next run.
        image=[0,1]
        for j in range(2,len(lift)+1):
            if s[j-2]:
                image.append(image[-1]+1)
            else:
                end=j
                while end<len(lift) and s[end-1]:
                    end+=1
                v=image[-1]+1
                while tuple(s[j-1:end-1])!=tuple(a[(v+l-1)%len(a)] for l in range(end-j)):
                    v+=1
                image.append(v)
        assert image[-1]<=len(src)
        for j,c in enumerate(lift,1):
            for r,t in enumerate(c):
                if not t:
                    continue
                if r:
                    assert src[image[j]-1][r]==image[t]
                else:
                    assert src[image[j]-1][0]>=image[t]
                    assert all(v not in image for v in range(image[t]+1,image[j]))
        stats['bracket']+=1
    x=answer(p)
    if x:
        assert x==solve(p),(p,x,solve(p))
        stats['period-rank']+=1


if __name__=='__main__':
    stats=Counter()
    for h,n in [(2,5),(3,4),(4,3)]:
        for p in tables(h,n):
            if not any(sum(bool(x) for x in c[1:])>1 for c in p):
                check(p,stats)
            if pattern(p):
                period(p,stats)
        print(h,n,stats,flush=True)
    rng=Random(733)
    for _ in range(8000):
        h=rng.randrange(2,10)
        p=[]
        for j in range(rng.randrange(2,11)):
            c=[rng.randrange(j+1)]+[0]*(h-1)
            c[rng.randrange(1,h)]=rng.randrange(j+1)
            p.append(tuple(c))
        check(tuple(p),stats,deep=False,rng=rng)
    for h in range(3,7):
        for a in product([0]+list(range(2,h+1)),repeat=3):
            if a[-1]!=h:
                q=path(a,h,keep=True)
                p=q[:-1]+(q[-1][:-1]+(1,),)
                period(p,stats)
    print('OK',stats)
