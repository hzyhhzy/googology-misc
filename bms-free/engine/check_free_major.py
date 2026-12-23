"""A direct test of the large-head rule, including the case of an empty head."""
from collections import Counter
from random import Random
from types import SimpleNamespace
from itertools import product
import free_solver
from free_solver import normalize,simple_red
from free_bms import expand,turn,fmt,parse
from free_major import key,o,solve,red,tree,FIRST,layer
from free_flexible import full,evaluate
from free_open_high import lift
from free_positive import full as fill
from free_loose import group
from free_activity import last
from parents import standard,diagonal
from check_free_single import build

D=diagonal(2,3)
ROOT=D[:1]
c=Counter()


def concrete(p,t,d=D):
    return evaluate(group(p,t,d,concrete))


def check(p,b=2,extra=True):
    v=key(p,b)
    c['tried']+=1
    if not v:
        return
    c['major']+=1
    c['first' if v.local==FIRST else 'above']+=1
    if not p[b-1][0]:
        c['empty']+=1
    if sum(f==1 for f,g in p[b-1:])>1:
        c['multiple']+=1
    if b>2:
        c['prefix']+=1
    assert last(p)==len(p)
    if v.local==FIRST:
        assert p[-1][1]!=1
    base=normalize(p[:b-1],budget=0).answer
    x=simple_red(p[:b-1],base)
    assert x
    y=red(p,b,x)
    z=solve(p,b,base,x)
    assert standard(z) and base<z and x<y<=z
    if b==2:
        assert y==z
    q=fill(p,b)
    assert red(q,b,x)==y
    t=tree(p,b,coloured=True,plain=True)
    if t.children:
        c['nested']+=1
    if not extra:
        return
    # A concrete computation, using a high enough end(P_D), with all
    # low holes filled. It must have no total length beyond the head.
    a=concrete(q,t)
    assert a.state.x==full(a).n
    assert lift(o.read_standard(a.state.x),o.read_standard(D))==v.local
    c['opened']+=1
    if old:=normalize(p,budget=0):
        assert old.answer==z,('previous',fmt(p),fmt(z),old)
        if u:=simple_red(p,old.answer):
            assert u==y
        c['cross']+=1
    if u:=solve(turn(p),b,base,x):
        assert z==u,(fmt(p),fmt(u),fmt(z))
        c['turn']+=1
    for j in range(3):
        a=expand(p,j)
        if w:=tree(a,b,coloured=True,plain=True):
            if p[-1][1]!=1:
                h=layer(a,w)
                assert o.cmp(h.local,v.local)<0
                c['head terms']+=1
        if u:=solve(a,b,base,x):
            assert u<z
            c['major terms']+=1
        elif len(a)<=9 and (u:=normalize(a,budget=0)):
            assert u.answer<z,(fmt(p),fmt(z),j,fmt(a),u)
            c['other terms']+=1


def run():
    for n in range(3,7):
        for t in product(*(product(range(i),range(min(i,3))) for i in range(2,n+1))):
            check(ROOT+t,extra=n<=5 or c['tried']%11==0)
        print(n,c,flush=True)
    r=Random(781)
    for i in range(10000):
        a=parse(r.choice(('00','00','00','00 00','00 11','00 11 01','00 11 22 02')))
        b=len(a)+1
        p=a+((r.randrange(2),0),)
        if r.randrange(2):
            p+=((b,b),(b+1,1))
        if r.randrange(3):
            p+=((1,r.choice([0,1,b])),)
        q=build(r,p,b,len(p)+r.randrange(1,6))
        q=tuple((r.randrange(2) if not f and j>b else f,g) for j,(f,g) in enumerate(q,1))
        q+=((r.choice([b,b,b+1]),r.choice([b,b,1,0])),)
        check(q,b,i%5==0)
    for a,z in (('00 00 22 31 12 22','00 11 22'),
                ('00 00 22 31 10 32','00 11 22 32'),
                ('00 00 22 31 12 31','00 11 22 31 31')):
        assert solve(parse(a))==parse(z)
    print('OK',c)


if __name__=='__main__':
    free_solver.free_major=SimpleNamespace(key=lambda *a:None,solve=lambda *a:None,red=lambda *a:None)
    run()
