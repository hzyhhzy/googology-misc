"""Compare closed fan operations with prior methods, with and without resets."""
from collections import Counter
from random import Random
from itertools import product

import free_pulses
from free_pulses import solve,compile_word,play,State
from free_bms import tables,parse,fmt,expand,control
from free_solver import simple_red
from check_free_split import answer
from free_colour import red
from parents import standard


def check(p,d,deep,start=2):
    d['examined']+=1
    a=compile_word(p,start,double=True)
    if not a:
        return
    v=p[:start-1]
    n=answer(v)
    if not n or not (x:=simple_red(v,n)):
        return
    z=play(*a,State(n,x))
    assert standard(z.n) and standard(z.x) and z.x<=z.n
    d['applicable']+=1
    if not compile_word(p,start):
        d['double']+=1
    if any(g<0 and f==0 for f,g in a[0].letters):
        d['passive']+=1
    if len(a[1])>1:
        d['multi']+=1
    b=answer(p)
    if b is not None:
        assert z.n==b,(fmt(p),start,fmt(z.n),fmt(b))
        d['old']+=1
        y=simple_red(p,b)
        if y:
            assert z.x==y,(fmt(p),start,fmt(z.x),fmt(y))
            d['red']+=1
    if not deep:
        return
    if w:=red(p,start,x):
        assert z.x==w,(fmt(p),fmt(z.x),fmt(w))
        d['ground']+=1
    if t:=solve(p):
        assert z==t
    old=()
    for k in range(3 if control(p[-1]) else 1):
        q=expand(p,k)
        if b:=answer(q):
            assert old<b<z.n,(fmt(p),fmt(q),fmt(old),fmt(b),fmt(z.n))
            old=b
            d['old-terms']+=1
        if t:=solve(q,start,n,x):
            assert t.n<z.n and t.x<=z.x and (not b or t.n==b),(p,q,t,z,b)
            d['own-terms']+=1


def random_body(r,n):
    p=((0,0),)
    choices=[1]
    while len(p)<n:
        i=len(p)+1
        if r.randrange(2) and i<n:
            p+=((r.randrange(2),1),(i,i))
            if r.randrange(2):
                p+=((i+1,r.choice((0,i))),)
        elif r.randrange(2):
            p+=((r.choice(choices+[0]),0),)
        else:
            p+=((r.randrange(2),r.choice(choices+[0])),)
        choices.append(i)
    return p


if __name__=='__main__':
    free_pulses.solve=lambda *args,**kw:None
    d=Counter()
    for p in tables(2,5):
        check(p,d,True)
    print('small',d,flush=True)
    for s in ['00 01 22','00 11 22','00 10 01 33','00 01 20 32','00 11 22 32']:
        q=parse(s)
        for p in tables(2,len(q)+2,q):
            check(p,d,d['examined']%4==0)
    print('tail',d,flush=True)
    r=Random(831)
    for i in range(1600):
        p=random_body(r,r.randint(5,10))
        check(p,d,i%10==0)
        if i%3==1:
            a=tuple((r.randrange(j),r.randrange(j)) for j in range(1,r.randrange(3,6)))
            q=a+tuple(tuple(x+len(a)-1 if x>=2 else x for x in c) for c in p[1:])
            check(q,d,i%10==1,len(a)+1)
    for i in range(850):
        t=random_body(r,r.randint(3,7))[1:]
        q=((0,0),(r.randrange(2),0))
        q+=tuple(tuple(x+1 if x>=2 else x for x in c) for c in t)+((2,2),)
        check(q,d,i%4==0)
    print('OK',d)
