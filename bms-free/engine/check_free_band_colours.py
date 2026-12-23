"""Check colour subsets against direct projections and actual terms."""
from free_bms import *
import free_band_colours
from free_band_colours import *
from free_activity import term
from free_projection import projection as prior
# Keep the reference solver independent even after integration.
free_band_colours.projection=lambda *a:None
from free_band import state as base
from check_free_stable import tables2
from collections import Counter
from random import Random
c=Counter()
rng=Random(765)
def test(p,deep):
 sel=frozenset(j for j,(f,g) in enumerate(p,1) if not f)
 q=base(p)
 assert q
 choose=rng.choice([sel,frozenset(rng.sample(list(sel),rng.randint(1,len(sel)))),frozenset([rng.choice(list(sel))])])
 for s in ({sel,choose}|({frozenset([i]) for i in sel} if deep else set())):
  c["all"]+=1
  v=projection(p,s)
  assert v and v<=q.n,(fmt(p),s,v,q)
  if s==sel:assert v==q.n,(fmt(p),s,v,q)
  if s=={1}:assert v==q.x,(fmt(p),s,v,q)
  if s!={1} and (u:=prior(p,s)) is not None:
   assert v==u,(fmt(p),s,v,u,q)
   c['prior']+=1
  if deep and any(p[-1]):
   for j in [1,2]:
    u,m=term(p,j,s)
    if (a:=projection(u,m)) is None:a=prior(u,m)
    if a is not None:
     assert (a<v if last(p,s)==len(p) else a==v),(fmt(p),s,v,fmt(u),m,a)
     c['terms']+=1
from sys import argv
width,randoms=map(int,argv[1:] or [5,4000])
for k in range(1,width+1):
 for i,p in enumerate(tables2(k)):
  try:test(p,k<=4 or i%(11 if k==5 else 149)==0)
  except Exception:
   print('FAIL',fmt(p),flush=True);raise
 print(k,c,flush=True)
for i in range(randoms):
 p=ONE
 for j in range(1,rng.randrange(2,4)):
  b=len(p)+1
  for v in range(rng.randrange(1,5)):
   p+=((rng.choice([0,0,1,*range(b,b+v)]),rng.choice([0,1]+([b] if v else []))),)
 try:test(p,i%10==0)
 except Exception:
  print('FAIL',fmt(p),flush=True);raise
 if i%500==499:print(i,c,flush=True)
print('OK',c)
