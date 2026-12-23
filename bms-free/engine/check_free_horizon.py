"""Cross-check the cofinal head calculation at actual principal inputs."""
from collections import Counter
from random import Random
from free_horizon import *
from free_loose import group,Tree
from free_weighted import scan
from free_bms import expand
from arithmetic import log_head,plus,head
from free_fan_length import omega,ONE
from check_free_stable import tables2
from parents import standard


def sample(y,k):
    t=log_head(y)
    v=plus(expand(t,k),ONE)
    assert standard(v) and v<t
    return omega(v)


def check(p,b,y,c,trial=False):
    t=log_head(y)
    if not t or not t[-1][0]:return
    qs=heads(p,b,y)
    c['tried']+=1
    for i,(u,z,l) in enumerate(qs,b):
        c['step']+=1
        if z:c['large' if l else 'small']+=1
        if not u.closed:c['open']+=1
        if not trial:continue
        for k in (1,2):
            d=sample(y,k)
            pulses,r=scan(group(p,Tree(b,i,()),d))
            v=log_head(r)
            a=u.row()
            assert standard(a.value) and (v<a.value or v==a.value and u.closed),(p,b,i,y,d,u,v)
            assert z==(i>b and i==pulses[-1].index+b-1)
            if z and not l and d>a.value:
                assert v==a.value
            c['compared']+=1


def run():
    c=Counter()
    for k in range(2,6):
        for i,p in enumerate(tables2(k)):
            check(p,2,red(p),c,k<=4 or i%17==0)
    print(c,flush=True)
    r=Random(2785)
    ys=[parse(w) for w in ('00 10 20','00 11','00 11 11','00 11 10 30','00 11 20','00 11 22')]
    assert all(standard(t) for t in ys)
    for j in range(25000):
        p=ONE
        for i in range(2,r.randrange(4,18)):
            p+=((r.choice([0,1,2,*range(i)] if i>2 else [0,1]),r.randrange(min(3,i))),)
        y=red(p) if j%10==0 else r.choice(ys)
        check(p,2,y,c,j%37==0)
        if j%5000==4999:print(j,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    run()
