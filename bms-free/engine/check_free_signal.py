"""Cross-check projected counts, physical increments and all exterior cuts."""
from collections import Counter
from functools import lru_cache
from random import Random
from sys import argv
from types import SimpleNamespace
from free_bms import tables,parse,fmt,turn,expand
from free_activity import last,term
from free_signal import project,length,visible,scanned,count,cut,series,play,routes,ONE
import free_solver


@lru_cache(8192)
def read(p):
    if r:=free_solver.normalize(p,budget=0):return r.answer


def red(p,n):
    return free_solver.simple_red(p,n)


def compare(p,marks,c,deep):
    m=frozenset(marks)
    ans=set()
    if v:=project(p,m-{1}):
        ans.add(length(v) if 1 in m else v.state.n)
    if (w:=visible(p,m)) is not None:ans.add(w)
    if (u:=scanned(p,m)) is not None:ans.add(u)
    assert len(ans)<=1,(p,m,ans)
    if not ans:return
    a=ans.pop()
    c['counts']+=1
    before=count(p[:-1],m-{len(p)}) if len(p)>1 else ()
    if before is not None:
        assert a>=before and (a>before)==(last(p,m)==len(p)),(p,m,a,before)
        c['activity']+=1
    if not deep or not any(p[-1]):return
    for k in (1,2):
        q,t=term(p,k,m)
        if (z:=count(q,t)) is not None:
            assert z<=a and (z<a)==(last(p,m)==len(p)),(p,q,m,t,k,a,z)
            c['count terms']+=1
    q,t=term(p,1,m)
    if len(p) in m:t=t|{len(q)+1}
    if (z:=count(turn(p),t)) is not None:
        assert z==a,(p,m,t,a,z)
        c['count turn']+=1


def check(p,c,deep):
    c['total']+=1
    if deep or len(p)<=5:
        marks={i for i,(f,g) in enumerate(p,1) if not f}
        for m in {frozenset({1}),frozenset(marks),frozenset(marks-{1})}:
            if m:compare(p,m,c,deep)
    values=set()
    for (n,x),b in routes(p,read,red):
        c['cuts']+=1
        values.add((n,x))
        if not deep:continue
        q,k=cut(p,b)
        kinds=tuple(next(iter(a),'-') for a in k)
        pre=p[:b-1]
        if (u:=play(q,kinds,read(pre),red(pre,read(pre)))):
            assert u==(n,x)
            c['play']+=1
    assert len(values)<=1,(p,values)
    if not values:return
    c['hit']+=1
    n,x=values.pop()
    if a:=read(p):
        assert n==a,(p,n,a)
        c['old']+=1
        if y:=red(p,a):
            assert y==x,(p,n,x,y)
            c['old red']+=1
    if deep and any(p[-1]):
        prev=()
        for k in range(3):
            q=expand(p,k)
            if len(q)>15:continue
            if z:=read(q):
                assert prev<z<n,(p,q,k,n,z)
                c['terms']+=1
                prev=z
                if p[-1]!=(1,0) and (t:=red(q,z)):
                    assert t<=x and (t<x)==(last(p)==len(p)),(p,q,t,x)
                    c['red terms']+=1


def sample(n,seed=952178):
    r=Random(seed)
    for _ in range(n):
        p=parse(r.choice(['00','00 00','00 01','00 11','00 10 21','00 11 00 22','00 00 22 32 42 51']))
        b=len(p)+1
        end={0:0,1:1}
        k=r.randrange(4)
        for i in range(b,b+r.randint(3,10)):
            g=r.choice([0,1,*range(b,i)])
            f=r.randrange(2) if end[g] else r.choice([0,1,*range(b,i)])
            if k==1 and f>=b:g=0
            if k==2:g=r.choice([0,1]+([b] if i>b else []))
            if k==3 and g>=b:
                f=r.randrange(g,i)
            p+=((f,g),)
            end[i]=end[g]
        yield p


def run(size=5,trials=2000):
    c=Counter()
    for i in range(2,size+1):
        for j,p in enumerate(tables(2,i)):
            check(p,c,i<5 or j%31==0)
        print(i,c,flush=True)
    for j,p in enumerate(sample(trials)):
        try:check(p,c,j%11==0)
        except:
            print('BAD',j,fmt(p),flush=True)
            raise
        if j%500==499:print('long',j+1,c,flush=True)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_signal=SimpleNamespace(routes=lambda *a:(),visible=lambda *a:None,
                                          count=lambda *a:None,scanned=lambda *a:None)
    run(*(int(s) for s in argv[1:]))
