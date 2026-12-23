"""Long flat inputs with both active and passive returns to b."""
from free_bms import turn,expand
from free_single_length import *
from random import Random
from collections import Counter
rng=Random(652343)
c=Counter()
def check(p):
    t=visible(p)
    v=solve(p)
    assert v,fmt(p)
    c['all']+=1
    w=log_head(v.x)
    if v.x!=w and any(f and g==1 for f,g in p[:t]):
        c['mixed']+=1
        m,z,g=bounds(p[1:t],2,w,v.x)
        h=max(z.value,g.value)
        assert h>=v.x and omega(max(h,rounded(m.value,h)))==omega(v.gamma)
        if m.value>h:c['extra']+=1
        if g.value>=z.value:
            c['gap-dominated']+=1
            assert not g.outer,fmt(p)
        if t<len(p) and any(q[1]==2 for q in p[t:]):c['heavy']+=1
        if c['all']%5==0:
            for k in range(3):
                q=expand(p,k)
                if domain(q):
                    u=solve(q)
                    assert u.n<v.n and u.x<=v.x,(fmt(p),fmt(q),u,v)
                    c['terms']+=1
            q=turn(p)
            if domain(q):
                u=solve(q)
                assert u==v,(fmt(p),fmt(q),u,v)
                c['turns']+=1

if __name__=='__main__':
    for _ in range(14000):
        p=parse(rng.choice(('00 10','00 10 22','00 10 22 32 20','00 10 00 31','00 10 01 31 22','00 10 20','00 10 20 20','00 10 00 31 20')))
        for j in range(rng.randint(1,4)):
            if rng.randrange(2):p+=((2,0),)
            n=rng.randint(1,7)
            s=len(p)+1
            for i in range(s,s+n):
                p+=((rng.choice([0]+list(range(s,i))),rng.randrange(3)),)
            if rng.randrange(2): p+=((len(p),rng.randrange(3)),)
        p+=((2,0),)
        if _%3==2:
            p+=((0,2),)
        check(p)
        if _%1000==0:print(_,c,flush=True)
    print(c)
