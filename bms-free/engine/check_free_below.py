"""Independent comparisons and structural checks below epsilon-zero."""
from __future__ import annotations
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from sys import argv

from free_bms import expand,fmt,parse,tables,turn
from free_decide import large
from free_cnf import ZERO,ONE,OMEGA,add,log,omega,mul_power,decode,encode,show
from free_below import series,step,normalize,projection
from free_frontier import diff
from free_projection import projection as general
from parents import diagonal,standard

rng=Random(38021507)
c=Counter()
EPS=diagonal(2,2)


def older(p,m):
    return general(p,m,complete_small=False)


def weights_as_columns(p,w,m):
    """Reify a finite list of detached weights, keeping colours separate."""
    q=[]
    addr=[0]
    marks=set()
    for i,((f,g),a) in enumerate(zip(p,w),1):
        if a==ONE:
            addr.append(len(q)+1)
            q.append((addr[f],addr[g]))
            if i in m:marks.add(len(q))
        else:
            assert g==0 and not any(i in j for j in p)
            b=len(q)
            addr.append(b+1)
            for j,k in encode(a):
                assert not k
                q.append((b+j if j else addr[f],0))
                if i in m and not j:marks.add(len(q))
    return tuple(q),frozenset(marks)


def sample(p,reference=True):
    lows=[i for i,(f,g) in enumerate(p,1) if not f]
    m=frozenset(i for i in lows if rng.randrange(2))
    if not m:m=frozenset([rng.choice(lows)])
    a=projection(p,m)
    assert a and a<EPS and standard(a),(p,m,a)
    if reference:
        z=older(p,m)
        if z is not None:
            assert a==z,(p,m,a,z)
            c['previous']+=1
    b=projection(p[:-1],m-{len(p)})
    assert a>=b
    y=decode(a)
    assert encode(y)==a
    assert encode(step(p,(ONE,)*len(p),m,1))==diff(b,a)
    c["colour"]+=1
    k=len(p)
    if any(p[-1]) and 2*k-p[-1][1 if p[-1][1] else 0]<=19:
        q=turn(p)
        u=p[-1][1] or p[-1][0]
        marks=m|frozenset(i+k-u for i in m if u<i<k or i==u and not p[-1][1])
        if k in m:marks|={len(q)}
        assert not large(q)
        assert projection(q,marks)==a,(p,m,q,marks)
        z=projection(q[:-1],marks-{len(q)})
        assert (a==b==z) or b<z<a,(p,m,a,b,z)
        c["one more copy"]+=1
    vac=[i for i,(_,g) in enumerate(p,1) if not g and not any(i in j for j in p)]
    if not vac:return
    two=add(ONE,ONE)
    choices=[two,OMEGA,add(OMEGA,ONE),omega(OMEGA),add(omega(two),OMEGA)]
    w=[ONE]*k
    for i in rng.sample(vac,rng.randint(1,min(2,len(vac)))):
        w[i-1]=rng.choice(choices)
    w=tuple(w)
    q,h=weights_as_columns(p,w,m)
    x=encode(series(p,w,m,1))
    assert projection(q,h)==x,(p,m,list(map(show,w)),q,h,x,projection(q,h))
    c["weights"]+=1
    if reference and len(q)<=9:
        z=older(q,h)
        if z is not None:
            assert x==z,(p,m,q,x,z)
            c["weighted previous"]+=1


def fresh(p):
    j=rng.randint(0,len(p))
    q=p+((j,0),(0,0),(len(p)+1,0))
    a=ZERO
    for v in [ONE,add(ONE,ONE),add(OMEGA,ONE),add(omega(OMEGA),ONE)]:
        x=step(q,(ONE,)*(len(q)-1)+(v,),frozenset([len(p)+2]),1)
        theta=log(x)
        assert theta>a and (theta==v if not j else theta==omega(log(theta)) and theta>=omega(v)),(p,j,v,theta)
        a=theta
        c['fresh']+=1


def check_index(full):
    import json
    a=json.loads(Path(__file__).with_name("free-2x5.json").read_text(encoding="utf8"))
    for key,(ans,_) in a.items():
        p=parse(key)
        z=parse(ans)
        y=normalize(p)
        if z>=EPS:
            assert y is None
            c['large']+=1
            continue
        assert y==z,(p,y,z)
        c['index']+=1
        lows=[i for i,(f,g) in enumerate(p,1) if not f]
        for k in (range(1,len(lows)+1) if full else [1]):
            for m in combinations(lows,k):
                r=older(p,set(m))
                if r is not None:
                    assert r==projection(p,m),(p,m,r)
                    c['old multiple' if k>1 else 'old single']+=1
        if full or c['index']%20==0:
            sample(p)
            fresh(p)
    print('index',c,flush=True)


def random_tables(length):
    for k in range(length):
        p=((0,0),)
        for j in range(1,rng.randint(4,12)):
            for _ in range(12):
                f=rng.randrange(j+1) if rng.randrange(4) else 0
                g=rng.randrange(j+1) if rng.randrange(4) else 0
                q=p+((f,g),)
                if not large(q):break
            else:q=p+((0,0),)
            p=q
        sample(p,len(p)<=9)
        if k%4==0:fresh(p)
        if k%2000==1999:print(k+1,c,flush=True)
    print('random',c,flush=True)


if __name__=="__main__":
    full="--full" in argv
    check_index(full)
    random_tables(12000 if full else 200)
