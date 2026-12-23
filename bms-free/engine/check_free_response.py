from free_response import *
from free_forest import FIRST
from check_free_single import build
from collections import Counter
from random import Random
from itertools import product
from parents import standard
from free_activity import last
from arithmetic import head
from free_single import layer
from functools import lru_cache

@lru_cache(None)
def ceiling(a,z):
    if o.cmp(a,z)<0: return a
    if not o.level(a): return o.regular(1)
    for i,t in enumerate(a):
        if not t.level:
            return o.add(a[:i],ceiling(a[i:],z))
        u=ceiling(t.body,z)
        if u!=t.body:
            b=o.omega(u) if t.kind==o.POWER else (o._term(t.kind,u),)
            return o.add(a[:i],b)
    return a

c=Counter()
values=tuple(map(parse,['00','00 10','00 10 20','00 11','00 11 21','00 11 21 31']))
def check(p,active=True):
    t=tree(p,coloured=True,plain=True)
    assert t
    tail=t
    while tail.children and tail.children[-1].end==tail.end:
        tail=tail.children[-1]
    a=response(p)
    assert bool(a)==(last(p)==len(p))
    c['examined']+=1
    if not a:return
    c['active']+=1
    if t.children:c['nested']+=1
    w=layer(p,t).local
    if o.cmp(w,FIRST)>=0:c['large']+=1
    if p[1][0]==0:c['empty']+=1
    old=()
    for z in values:
        b=response(p,z)
        assert o.cmp(old,b)<0 and o.cmp(b,a)<0,(fmt(p),z,b,a,old)
        l=ceiling(b,o.read_standard(z))
        assert o.cmp(l,a)>=0,(fmt(p),fmt(z),o.show(l),o.show(b),o.show(a))
        c['checked']+=1
        old=b
def run():
 r=Random(421)
 for n in range(3,6):
    for t in product(*(product(range(i),range(min(i,3))) for i in range(2,n))):
        for j in range(1,n):
            check(ONE+t+((j,1),))
    print(c,flush=True)
 for i in range(14000):
    def make(p,b,k):
        slots=[b,0,1]
        while len(p)<k:
            j=len(p)+1
            f=r.choice(slots+slots[3:]+[b])
            if j<k and r.randrange(5)==0:
                p=make(p+((f,r.randrange(2)),),j,r.randint(j+1,k))
            else:
                p+=((f,r.choice((0,1,b,b))),)
                slots.append(j)
        return p
    p=make(ONE+((r.randrange(2),r.randrange(2)),),2,r.randrange(5,11))
    tail=tree(p,coloured=True,plain=True)
    b=2
    while tail.children and tail.children[-1].end==tail.end and r.randrange(2):
        tail=tail.children[-1]
        b=tail.first
    k=[j for j in range(b,len(p)+1) if all(not(t.first<=j<=t.end) for t in tail.children)]
    for _ in range(1):
        v=p+((r.choice(k),1),)
        if (t:=tree(v,coloured=True,plain=True)):
            check(v)
    if i%2000==0:print(c,flush=True)
 print('OK',c)

if __name__=='__main__':run()
