"""Check the weighted fan algorithm against physical packets and true descents."""
from collections import Counter
from random import Random
from free_bms import expand
from free_activity import term
from free_fan_length import solve
from free_weighted import *
from free_solver import normalize
import free_colour as C


def all_fans(n,p=((0,0),)):
    if len(p)==n:
        yield p
    else:
        for f in range(len(p)+1):
            for g in (0,1):
                yield from all_fans(n,p+((f,g),))


def check(p,w,marks,d,ref):
    c=cells(p,w,marks)
    z=evaluate(c)
    d['fan']+=1
    v=selected(z.word,lambda _:True,2)
    assert standard(v)
    ps,_=scan(c)
    d['high']+=len(ps)-1
    for e in ps[1:]:
        if intervals(c,e):
            d['large']+=1
        if e.index>1 and weight(c[e.index-1])==e.value:
            d['stop']+=1
    if not w and marks is None:
        prev=solve(p)
        assert v==prev.n and z.state.x==prev.x,(p,v,z.state,prev)
        d['plain']+=1
    if w and marks is None and ref:
        q,j=materialize(p,w)
        if a:=normalize(q,budget=0):
            assert v==a.answer,(p,w,fmt(q),fmt(v),a)
            d['physical']+=1
    if ref and (a:=C.evaluate(c)):
        assert a.state==z.state and selected(a.word,lambda _:True,2)==v,(p,a,z)
        d['balanced']+=1
    if len(p)==1 or w.get(len(p),ONE)!=ONE:
        return
    ms=[i for i,x in enumerate(c,1) if x.mark]
    f,g=p[-1]
    u=g or f
    if g and f and z.state.x>evaluate(c[:-1]).state.x:
        x=evaluate(c[:-1]).state.x
        for j in range(3):
            q=p[:-1]+((f,0),)
            trial=projection(q,{**w,len(p):x},ms)
            assert x<trial.state.x<z.state.x and trial.state.n<=z.state.n
            x=trial.state.x
            d['trials']+=1
    last=None
    for k in (0,1,3):
        s,tags=term(p,k,ms)
        if not s or not fan(s) or (p[-1]==(1,0) and k):
            continue
        ww={i:a for i,a in w.items() if i<len(p)}
        if u:
            for j in range(1,k+1):
                for i,a in w.items():
                    if u<=i<len(p):
                        ww[i+j*(len(p)-u)]=a
        a=projection(s,ww,tags)
        n=selected(a.word,lambda _:True,2)
        assert a.state.n<=z.state.n and a.state.x<=z.state.x and n<=v,(a,z,k,s,n,v)
        if marks is None:
            assert n<v and (not last or not u or n>last),(s,k,n,v)
        last=n
        d['terms']+=1


if __name__=='__main__':
    d=Counter()
    r=Random(423664)
    ws=[parse(s) for s in ('00','00 10','00 10 20','00 11','00 11 11','00 11 20','00 11 22')]
    for n in range(2,6):
        for p in all_fans(n):
            check(p,{},None,d,False)
            if n<5:
                for i,(f,g) in enumerate(p,1):
                    if not g:
                        check(p,{i:ws[-1]},None,d,True)
        print(n,d,flush=True)
    # Low intervals whose internal weights can exceed a later high answer.
    for i in range(1600):
        a=r.choice(ws[3:])
        p=parse(r.choice(('00 01 20 10 21','00 01 20 11 20','00 00 21 20 10 21',
                          '00 01 20 00 41 40 10 21','00 01 20 11 20 40')))
        w={j:a for j,(f,g) in enumerate(p,1) if f>1 and not g and j<len(p)}
        check(p,w,None,d,False)
    print('large',d,flush=True)
    for j in range(6000):
        n=r.randrange(2,10)
        p=((0,0),)+tuple((r.randrange(i),r.randrange(2)) for i in range(2,n+1))
        w={i:r.choice(ws) for i,(f,g) in enumerate(p[:-1],1) if not g and r.randrange(5)<3}
        ms=[i for i,(f,g) in enumerate(p,1) if not f and i>1 and r.randrange(2)] if j%4==1 else None
        check(p,w,ms,d,j<1000)
        if j%2000==1999:
            print(j+1,d,flush=True)
    print('OK',d)
