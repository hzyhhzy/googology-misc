"""Check the exact maps and inductive cases of free-fill.zh-CN.md."""
from collections import Counter
from random import Random
from free_bms import *
from free_fill import *
from free_solver import normalize


def shortcuts(p,q,f):
    """The lifted positive high edges are direct. Low detours are isolated."""
    assert f[0]==0 and len(f)==len(p)+1 and f[-1]<=len(q)
    used_high=set()
    for i,c in enumerate(p,1):
        assert f[i]>f[i-1]
        for r,a in enumerate(c[1:],1):
            if a:
                assert q[f[i]-1][r]==f[a]
                used_high.add(f[a])
    for i,c in enumerate(p,1):
        if c[0]:
            at=q[f[i]-1][0]
            while at>f[c[0]]:
                assert at not in used_high
                at=q[at-1][0]
            assert at==f[c[0]]


def check_fill(p,item,k,ct):
    q=item.apply(p)
    n=len(p)
    m=control(p[-1])
    y=expand(q,k)
    w,r=(item.witness,item.row) if isinstance(item,Fill) else (item.start+1,2)
    if w==n and m==r:
        b=p[-1][r-1]
        d=n-b
        if isinstance(item,Fill):
            ct['parent']+=1
            x=expand(p,k+1)
            f=[i if i<b else i+d for i in range(len(y)+1)]
        else:
            ct['before']+=1
            x=expand(p,2*k+1)
            f=list(range(b))
            for j in range(k+1):
                a=b+2*j*d
                f.extend(range(a,a+d-1))
                f.append(a+d)
        shortcuts(y,x,f)
        return
    ct['earlier' if w<n else 'higher']+=1
    x=expand(p,k+(w==n))
    u=p[-1][m-1] if m else n
    candidates=[(item.start+j*(n-u),w+j*(n-u)) for j in range(k+1)] if u<=item.start else [(item.start,w)]
    for z,b in reversed(candidates):
        if x[z-1][0]!=y[z-1][0]:
            selected=Fill(z,b,r) if isinstance(item,Fill) else Before(z)
            assert selected.find(x)==y[z-1][0],(item,p,k,selected,x,y)
            x=selected.apply(x)
    assert x[:len(y)]==y,(item,p,k,x,y)


def check_low(p,i,k):
    x=expand(p,k)
    y=expand(lower(p,i),k)
    assert len(x)==len(y)
    for j in range(len(x),0,-1):
        if x[j-1]!=y[j-1]:
            assert j in redundant(x),(p,i,k,x,y)
            x=lower(x,j)
    assert x==y


def row(p,ct,independent=False):
    for item in choices(p):
        for k in (0,1,2):
            check_fill(p,item,k,ct)
        if independent:
            a=normalize(p)
            b=normalize(item.apply(p))
            if a and b:
                assert a.answer==b.answer,(p,item,a,b)
                ct['compared']+=1
    for i in redundant(p):
        for k in (0,1,2):
            check_low(p,i,k)
            ct['redundant']+=1


if __name__=='__main__':
    ct=Counter()
    for h,n in [(2,4),(3,3),(2,5),(3,4)]:
        for p in tables(h,n):
            row(p,ct,True)
        print(h,n,ct,flush=True)
    rng=Random(82943)
    for _ in range(18000):
        h=rng.randint(2,8)
        n=rng.randint(3,12)
        p=tuple(tuple(rng.randrange(i) for _ in range(h)) for i in range(1,n+1))
        row(p,ct)
    print('OK',ct)
