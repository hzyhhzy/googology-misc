"""Direct tests for base change, nested activations, and concrete cut transport."""
from collections import Counter
from itertools import chain
from random import Random

from arithmetic import next_epsilon
from parents import standard,diagonal
from free_bms import expand,fmt,parse
from free_open import E,sector
from free_open_high import forecast,formal,lift,specialize
from free_open_balanced import tree,calculate,solve
from free_fan import o
from check_free_open import actual,inputs,answer
from check_free_open_nested import nested
import free_open_balanced


def check(p,d,level):
    t=tree(p)
    if not t:
        return
    d['parsed']+=1
    w=calculate(p,t)
    if not w:
        assert t.children
        d['over']+=1
        return
    d['balanced']+=1
    ans=solve(p)
    assert standard(ans)
    if not t.children:
        assert ans==forecast(p),(fmt(p),fmt(ans),fmt(forecast(p)))
        assert w.state==formal(sector(p))
        d['flat']+=1
    if a:=answer(p):
        assert a==ans,(fmt(p),fmt(a),fmt(ans))
        d['agree']+=1
    if not level:
        return
    variants=(E,next_epsilon(E))
    if level>=2:
        variants+=diagonal(2,3),parse('00 11 20 33')
    for e in variants:
        base=o.read_standard(e)
        z=calculate(p,t,e)
        assert z
        for x,y in zip(w.state,z.state):
            a=lift(o.read_standard(x))
            b=o.read_standard(y)
            assert lift(b,base)==a and specialize(a,base)==b,(fmt(p),fmt(e),x,y)
            d['substitutions']+=1
        if e<=next_epsilon(E) or len(p)<=4:
            q=actual(p,e)
            if n:=answer(q):
                assert n==z.state.n,(fmt(p),fmt(e),fmt(q),fmt(n),fmt(z.state.n))
                d['ground']+=1
            if (p[-1][1] or p[-1][0])>1:
                for k in range(3):
                    assert actual(expand(p,k),e)==expand(q,k)
                    d['transport']+=1
    for k in range(3):
        q=expand(p,k)
        v=solve(q)
        if v:
            assert v<ans,(fmt(p),k,fmt(q),fmt(v),fmt(ans))
            d['terms']+=1


if __name__=='__main__':
    free_open_balanced.solve=lambda *args,**kw:None
    d=Counter()
    for n in range(2,7):
        for p in chain(inputs(n),nested(n)):
            check(p,d,2 if n<=5 else int(any(g>=3 for f,g in p)))
        print(n,d,flush=True)
    r=Random(801)
    for i in range(1000):
        u=r.randint(3,6)
        j=u+r.randint(1,4)
        n=j+r.randint(0,3)
        q=[(0,0),(1,1)]
        for i in range(3,u):
            q.append((r.randrange(1,i),r.randrange(3)))
        q.append((r.randrange(1,u),1))
        for i in range(u+1,j+1):
            q.append((r.choice([1]+list(range(u,i))),u if i==j else r.choice([0,1,u])))
        for i in range(j+1,n+1):
            q.append((r.choice(list(range(1,u))+list(range(j+1,i))),r.randrange(3)))
        check(tuple(q),d,0)
    assert solve(parse('00 11 22 31 14'))==parse('00 11 22 31 11 50')
    print('OK',d)
