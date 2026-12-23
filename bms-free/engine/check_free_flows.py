"""Compare relative symbolic values with independent concrete packet evaluations."""
from collections import Counter
from random import Random
from free_flows import *
from free_horizon import o
from free_flexible import core,length,evaluate
from free_colour import Position
from free_separate import diff
from free_activity import last
from check_free_horizon import sample
from check_free_stable import tables2
from parents import standard


def direct(p,b,d,s):
    c,a=build(p,b,Limit(log_head(d)),s)
    def count(c):
        if not c:return ()
        z=tuple(Position(f,None if t is None else core(omega(t.value),h.value if h else None),m)
                for f,t,m,h in c)
        out=evaluate(z)
        return length(out) if s=='all' or s=='M' and p[b-1][0] else out.state.n
    w=diff(count(c[:-1]),count(c))
    if w:
        assert len(o.read_standard(w))==1,(p,b,d,s,w)
        return Limit(log_head(w))


def check(p,b,y,c,compare=False):
    t=log_head(y)
    if not t or not t[-1][0]:return
    a=measure(p,b,y)
    c['tried']+=1
    assert a.size is not None
    assert bool(a.marks)==(last(p)==len(p)),(p,a)
    if not compare:return
    for j in (1,2):
        d=sample(y,j)
        q=measure(p,b,d,True)
        for tag,m,v in zip(('M','D','G','all'),q,a):
            n=direct(p,b,d,tag)
            assert m==n,(p,b,d,tag,'mine',m,'direct',n)
            assert bool(m)==bool(v),(p,b,d,tag,m,v)
            if m:
                assert m.value<v.value or m.value==v.value and v.outer,(p,b,d,tag,m,v)
                c['nonzero']+=1
            c['compared']+=1


def run():
    c=Counter()
    # A closed epsilon weight can meet the last pulse exactly.
    for case in ('00 10 22 31','00 01 22 31','00 01 22 31 20'):
        p=parse(case)
        for arg in ('00 11 21','00 11 22','00 11 22 33','00 11 21 10'):
            d=parse(arg)
            for tag,m in zip(('M','D','G','all'),measure(p,2,d,True)):
                assert m==direct(p,2,d,tag)
                c['closed']+=1
    for k in range(2,6):
        for i,p in enumerate(tables2(k)):
            check(p,2,red(p),c,k<=4 or i%11==0)
        print(k,c,flush=True)
    r=Random(1088)
    ys=[parse(w) for w in ('00 10 20','00 11','00 11 11','00 11 10 30','00 11 20','00 11 22')]
    for j in range(12000):
        p=ONE
        for i in range(2,r.randrange(4,14)):
            p+=((r.choice([0,1,2,*range(i)] if i>2 else [0,1]),r.randrange(min(3,i))),)
        y=red(p) if j%6==0 else r.choice(ys)
        try:check(p,2,y,c,j%8==0)
        except Exception:
            print('input',j,p,y)
            raise
        if j%2000==1999:print(j,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    run()
