"""Check the filling in arbitrary continuations and the prefix-sensitive value."""
from collections import Counter
from random import Random
from free_bms import Row,tables,fmt,parse,expand,control
from free_surround import choices,gate,finish
from check_free_split import answer
from free_solver import simple_red


def check(p,d):
    for b,t in choices(p):
        d['applicable']+=1
        g=next(v for v in choices(p) if v==(b,t))
        q=g.apply(p)
        assert gate(q,b,t)
        a=answer(p)
        z=answer(q)
        if a and z:
            assert a==z,(p,q,a,z)
            d['context']+=1
        if t<len(p):
            m=control(p[-1])
            u=p[-1][m-1] if m else len(p)
            for k in (0,1,2):
                x=expand(p,k)
                y=expand(q,k)
                if u>1:
                    while x!=y:
                        i=next(j for j,c in enumerate(x,1) if y[j-1]!=c)
                        w=next(s for s in choices(x) if s.start==i)
                        x=w.apply(x)
                elif k:
                    l=len(p)-1
                    for j in range(k+1):
                        rr=x[j*l:]
                        assert rr[0][1]==0
                        sub=((0,0),)+tuple((f-j*l if f else 0,h-j*l if h else 0)
                                           for f,h in rr[1:])
                        assert gate(sub,b,t)
                        a0=j*l+b-1
                        x=x[:a0]+((j*l+1,x[a0][1]),)+x[a0+1:]
                else:
                    x=g.apply(x)
                assert x==y
                d['copies']+=1
        v=p[:b-1]
        if (n:=answer(v)):
            u=finish(p[:t],n,simple_red(v,n))
            if u is not None:
                rank,red=u
                if x:=answer(p[:t]):
                    assert x==rank,(p[:t],rank,red,x)
                    d['rank']+=1
                if x:=answer(q[:t]):
                    assert x==rank,(q[:t],rank,red,x)
                    d['rank']+=1


if __name__=='__main__':
    d=Counter()
    for p in tables(2,5):
        check(p,d)
    for w in ['00 01 10 22','00 01 11 22','00 00 21 10 22','00 01 10 21 32']:
        a=parse(w)
        for p in tables(2,len(a)+2,a):
            check(p,d)
        print(w,d,flush=True)
    r=Random(1729)
    for _ in range(300):
        n=r.randrange(2,6)
        a=tuple((r.randrange(i),r.randrange(i)) for i in range(1,n+1))
        p=a+((0,1),(1,r.randrange(2)),(n+1,n+1),(r.randrange(n+4),r.randrange(n+4)))
        check(p,d)
    print('OK',d)
