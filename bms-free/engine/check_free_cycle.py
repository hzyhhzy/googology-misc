from collections import Counter
from random import Random
from free_bms import *
from free_peak import normalize as peak_nf,peak
from free_unary import unary
from free_scan import normalize as scan
from free_cycle import solve
from check_free_scan import random_multi
from parents import standard


def test(p,ct,deep=False):
    ct["all"]+=1
    v=solve(p,limit=24)
    if not v:
        return
    ans=v.answer
    assert standard(ans)
    ct[v.reason]+=1
    ct["longest"]=max(ct["longest"],v.turns)
    old=unary(p) or peak(p)
    if old:
        ct["old"]+=1
        assert peak_nf(p)==ans,(p,v,peak_nf(p))
    if (r:=scan(p)) is not None:
        assert r==ans,(p,r,ans)
    elif not old:
        ct["new"]+=1
        deep=True
    if deep:
        w=solve(turn(p),limit=24)
        assert w and w.answer==ans,("turn",p,v,w)
        z=[scan(expand(p,k)) for k in (0,1,2,4)]
        assert None not in z and z[0]<z[1]<z[2]<z[3]<ans,(p,v,z)


if __name__=='__main__':
    ct=Counter()
    for h,n in [(2,4),(3,3),(2,5),(3,4),(4,3)]:
        for p in tables(h,n):
            test(p,ct,n<5 and n*h<10)
        print(h,n,ct,flush=True)
    rng=Random(15234)
    for _ in range(1000):
        test(random_multi(rng),ct,True)
    print("OK",ct)
