"""Materialize grey gaps, tags and low instructions independently of free_limits."""
from collections import Counter
from itertools import product
from random import Random
from arithmetic import head,log_head,times
from free_bms import parse,fmt
from free_fan import o
from free_fan_length import ONE,omega
from free_single_length import detach,visible,solve,projection,bounds,rounded
from free_weighted import projection as fixed
from free_limits import Limit,evaluate
from parents import diagonal

E=diagonal(2,2)
D=diagonal(2,3)


def materialize(q,w,m,d,r):
    """Low-only d. Give each G a separate marked address and weight r."""
    assert not any(g for f,g in d)
    out=[]
    idx={0:0}
    greys=set()
    tags=set()
    weights={}
    for j,(f,g) in enumerate(q,1):
        a=idx[j]=len(out)+1
        if j in w:
            assert not g
            greys.add(a)
            weights[a]=r
            out.extend(((0,0),(idx[f],0)))
            out.extend((a if s==1 else a+s,0) for s,t in d[1:])
        else:
            if j in m:
                tags.add(a)
            out.append((idx[f],g))
    return tuple(out),weights,greys,tags


def same(h,v):
    def log(t):
        return Limit(log_head(t)) if t else None
    return (h.x==v.x and h.b==log(v.n) and
            h.gamma==(Limit(v.gamma) if v.gamma is not None else None))


def check(p,c,rng):
    p=p[:visible(p)]
    if not any(g==1 for f,g in p):
        return
    u=projection(p)
    if o.level(u.local):
        return
    w=o.encode(u.local)
    y=omega(w)
    if w>=y:
        return
    q,a,m=detach(p[1:],2,y)
    c['active']+=1
    arg=Limit(w,False,False)
    sizes=[]
    for marks in (None,m):
        v=evaluate(q,a,Limit(w),marks)
        t=fixed(q,a,marks).state
        assert same(v,t),(fmt(p),marks,v,t)
        c['fixed']+=1
        assert v.x==w and v.gamma==v.b
        l=evaluate(q,a,arg,marks)
        assert l.b.value<=v.b.value and l.b==l.gamma
        sizes.append(l.b)
    if any(f and g==1 for f,g in p):
        logn,z,g=bounds(p[1:],2,w,y)
        h=max(w,z.value,g.value)
        assert head(h)==h and h>=y and (g.value<z.value or not g.outer)
        assert omega(max(h,rounded(logn.value,h)))==solve(p).n
        if logn.value>h:
            c['large ordinary']+=1
        c['small']+=1
    if y>=E:
        c['pulses']+=1
        return
    d=rng.choice((y,parse('00 10'),parse('00 10 10'),parse('00 10 20')))
    r=rng.choice((ONE,d,E,D))
    v=Limit(log_head(d))
    grey=Limit(log_head(times(r,d)))
    Q,W,G,T=materialize(q,a,m,d,r)
    for marks,marks2,extra in (((),G,grey),(m,T,None),(None,None,grey)):
        h=evaluate(q,a,v,marks,grey=extra)
        t=fixed(Q,W,marks2).state
        assert same(h,t),(fmt(p),fmt(Q),fmt(d),fmt(r),marks,h,t)
        c['physical']+=1


def test():
    c=Counter()
    rng=Random(11928)
    for n in range(4,7):
        for w in product(*(product([0]+list(range(2,i)),range(3)) for i in range(3,n+1))):
            check(parse('00 10')+w,c,rng)
        print(n,c,flush=True)
    for j in range(3500):
        p=parse(rng.choice(('00 10','00 10 22','00 10 22 32 20','00 10 00 31',
                            '00 10 01 31 22','00 10 20','00 10 00 31 20')))
        for _ in range(rng.randint(1,3)):
            if rng.randrange(2):
                p+=((2,0),)
            b=len(p)+1
            for i in range(b,b+rng.randint(2,6)):
                p+=((rng.choice([0]+list(range(b,i))),rng.randrange(3)),)
        p+=((2,0),)
        check(p,c,rng)
    print('OK',c)


if __name__=='__main__':
    test()
