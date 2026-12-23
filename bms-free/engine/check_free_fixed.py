"""Exercise fixed points, finite alphabets for all trial lengths, and rank bounds."""
from collections import Counter
from random import Random
from free_bms import tables,expand,fmt,parse,control
import free_fixed as f
from free_solver import simple_red
from check_free_split import answer
from free_epsilon import iterate
from free_words import atom,join,ideal
from free_local import relative,Obstruction
from parents import standard,diagonal


def check(p,c,deep):
    c['tested']+=1
    if not f.witness(p):
        return
    c['patterns']+=1
    if not (z:=next(routes(p,answer,simple_red),None)):
        return
    y,t=z
    c['used']+=1
    if t>2:
        c['prefix']+=1
    if a:=answer(p):
        assert y==a,(p,t,fmt(a),fmt(y))
        c['old']+=1
    if deep:
        h=len(p[0])
        cap=f.bound(p,t)
        tok=atom((p[-1][0],)+(0,)*(h-1))
        eps=((0,)*h,(1,1)+(0,)*(h-2))
        for tail in (tok,join(tok,tok),ideal(((tok,eps),))):
            w=relative(p[:-1],t,tail=tail)
            assert not isinstance(w,Obstruction) and w.letters<=cap,(p,w,t,cap)
            c['support']+=1
        for j in range(3):
            q=expand(p,j)
            if v:=answer(q):
                assert v<y,(p,t,j,fmt(v),fmt(y))
                c['terms']+=1


if __name__=='__main__':
    for a in ['00','00 11','00 11 21','00 11 22','000','000 111','0000']:
        x=parse(a)
        y=f.next_fixed(x)
        assert y>x and standard(y) and iterate(x,y)==y
        assert iterate(x[:1],y)==y
        print(a,fmt(y),flush=True)
    routes=f.routes
    f.routes=lambda *a:()
    c=Counter()
    for h,n in ((2,5),(3,4),(4,3)):
        for p in tables(h,n):
            check(p,c,True)
        print(h,c,flush=True)
    r=Random(34215)
    for i in range(1900):
        h=2 if i%4 else r.randint(3,5)
        z=(0,)*h
        b=r.randint(1,4)
        p=tuple(tuple(r.randrange(j) for _ in range(h)) for j in range(1,b))
        p+=(z if b==1 else (1,)+z[1:],)
        for j in range(b+1,b+r.randint(1,3)):
            p+=(tuple(r.randrange(j) for _ in range(h)),)
        t=r.randint(b+1,len(p)+1)
        k=r.randrange(1,h)
        p+=((b,)+z[1:k]+(b,)+z[k+1:],)
        k=r.randrange(1,h)
        p+=((t,)+z[1:k]+(1,)+z[k+1:],)
        check(p,c,i%17==0)
    print('OK',c)
