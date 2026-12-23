"""Cross-check nested light layers against independent reductions and concrete weights."""
from collections import Counter
from itertools import product
from random import Random

from arithmetic import next_epsilon
from parents import standard
from free_bms import expand, fmt, parse
from free_open import E, sector
from free_open_high import forecast, formal
from free_open_nested import tree, calculate, first, solve
from free_fan import o
import free_open_nested
from check_free_open import inputs, actual, answer


def check(p,d,deep):
    t=tree(p)
    if t is None:
        return
    d['parsed']+=1
    w=calculate(p,t)
    active=first(p,t)
    if w is None and not active:
        return
    assert bool(w)!=bool(active)
    ans=solve(p)
    assert standard(ans)
    d['nested' if t.children else 'flat']+=1
    d['light' if w else 'first']+=1
    if c:=sector(p):
        assert ans==forecast(p),(fmt(p),w,active,fmt(ans),fmt(forecast(p)))
        if w:
            assert w.state==formal(c),(fmt(p),w.state,formal(c))
        d['flat-check']+=1
    if old:=answer(p):
        assert old==ans,(fmt(p),fmt(old),fmt(ans))
        d['rank']+=1
    if deep:
        for e in E,next_epsilon(E):
            q=actual(p,e)
            r=calculate(p,t,e).state.n if w else next_epsilon(e)
            if a:=answer(q):
                assert a==r,(fmt(p),fmt(q),fmt(a),fmt(r))
                d['ground']+=1
        if active:
            x=()
            for k in range(3):
                q=expand(p,k)
                u=tree(q)
                z=calculate(q,u) if u else None
                if z is not None:
                    assert x<z.state.n<next_epsilon(E),(fmt(p),k,z)
                    x=z.state.n
                    d['crossing-terms']+=1
        for k in range(3):
            q=expand(p,k)
            if a:=answer(q):
                assert a<ans,(fmt(p),k,fmt(q),fmt(a),fmt(ans))
                d['terms']+=1


def nested(n):
    for tail in product(*(tuple(product(range(1,i),range(i))) for i in range(3,n+1))):
        if any(g>=3 for f,g in tail):
            yield ((0,0),(1,1))+tail


if __name__=='__main__':
    # Keep the previously established comparison routes independent.
    free_open_nested.solve=lambda *args,**kw:None
    d=Counter()
    for n in range(2,7):
        for p in inputs(n):
            check(p,d,n<=5)
        if n>=4:
            for p in nested(n):
                check(p,d,n<=6)
        print(n,d,flush=True)
    assert solve(parse('00 11 10 32 41 15'))==parse('00 11 21 31 41 11 60')
    r=Random(5829)
    for _ in range(800):
        u=r.randint(3,6)
        j=u+r.randint(1,3)
        n=j+r.randint(0,3)
        q=[(0,0),(1,1)]
        for i in range(3,u):
            q.append((r.randrange(1,i),r.randrange(3)))
        q.append((r.randrange(1,u),1))
        for i in range(u+1,j+1):
            q.append((r.choice([1]+list(range(u,i))),u if i==j else r.choice([0,1,u])))
        for i in range(j+1,n+1):
            q.append((r.choice(list(range(1,u))+list(range(j+1,i))),r.randrange(3)))
        check(tuple(q),d,False)
    print('OK',d)
