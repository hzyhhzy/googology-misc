"""Verify branch tests, changing bases, positive completions and true copies."""
from free_bms import expand
from types import SimpleNamespace
import free_solver
from free_stable import *
from itertools import product
from free_solver import simple_red,normalize
from free_single import layer,FIRST
from free_activity import last
from collections import Counter
from free_positive import full
from arithmetic import next_epsilon
from random import Random
from check_free_single import build
r=Random(314)
c=Counter()
def go(p,check=False,flat=False):
 t=tree(p,coloured=True,plain=True)
 v=layer(p,t)
 s=profile(p)
 c['tried']+=1
 if flat:assert bool(s)==(v.exact==v.local and o.cmp(v.local,FIRST)<0)
 if not s:return
 a=red(p)
 c['stable']+=1
 if o.level(v.local):c['nonzero']+=1
 assert standard(a)
 if not flat and t.children:c['nested']+=1
 if s[-1][0]:assert last(p)==len(p)
 assert bool(s[-1][0])==(last(p)==len(p))
 n=solve(p)
 if n:c['total']+=1
 if check:
    u=counts(p,t)
    d=next_epsilon(o.encode(u.raw),2) if u.raw else diagonal(2,2)
    assert lift(measure(p,t,d),o.read_standard(d))==u.formal
    c['special']+=1
    if (z:=normalize(p,budget=0)):
        c['cross']+=1
        if n:assert z.answer==n,(p,a,n,z)
        assert a<=z.answer<=red(full(p)),(p,a,z)
        if y:=simple_red(p,z.answer):
            assert a==y,(p,a,y,z)
            c['oldX']+=1
    for j in range(3):
        q=expand(p,j)
        if len(q)<=1:continue
        u=red(q)
        if u is not None:
            assert u<=a,(p,q,a,u)
            c['terms']+=1
        elif p[-1][1]!=1 and p[-1] not in ((1,0),(2,0)):
            print('no match',fmt(p),fmt(q));raise Exception()
def tables2(k):
 for t in product(*(product(range(i),range(min(i,3))) for i in range(2,k+1))):
    yield ONE+t
def run():
 for k in range(2,7):
  for i,p in enumerate(tables2(k)):
     go(p,i%29==0 or k<=4,True)
  print(k,c,flush=True)
 for i in range(24000):
  p=build(r,ONE+((r.randrange(2),r.randrange(2)),),2,r.randrange(5,14))
  p=tuple((r.randrange(2) if not f and j>1 else f,g) for j,(f,g) in enumerate(p,1))
  go(p,i%9==0)
  if i%4000==0:print(i,c,flush=True)
 print(c)
 assert solve(parse("00 10 12 31 22"))==parse("00 11 20 33")
 assert not profile(parse("00 00 22 31 21 50"))
 print("OK")
if __name__=='__main__':
 free_solver.free_stable=SimpleNamespace(red=lambda *a:None,solve=lambda *a:None)
 run()
