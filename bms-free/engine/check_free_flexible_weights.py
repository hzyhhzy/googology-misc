"""Realize each packet as a low table with explicit markers and rigid weights."""
from free_flexible import *
from free_bms import parse,fmt
import free_weighted as rigid
from arithmetic import times
from random import Random
from collections import Counter
rng=Random(13252)
weights=tuple(parse(s) for s in ('00','00 10','00 10 10','00 10 20','00 11','00 11 11','00 11 21','00 11 22','00 11 22 33'))
cnt=Counter()
def test(j):
    n=rng.randrange(3,10)
    addr={0:0}
    cells=[]
    q=[]
    wt={}
    marks=set()
    def put(f,g,w,mark):
        q.append((f,g))
        if w!=ONE:wt[len(q)]=w
        if mark:marks.add(len(q))
    for i in range(1,n+1):
        u=addr[i]=len(q)+1
        f=rng.randrange(i)
        g=int(i>1 and rng.random()<0.32)
        mark=i>1 and not f and rng.randrange(2)
        if g or rng.randrange(3)==0:
            x=ONE if g else rng.choice(weights)
            pay=None if g else start(x)
            put(addr[f],g,x,mark)
        else:
            d=rng.choice(weights[1:4])
            r=rng.choice(weights)
            v=rng.choice(((),(),rng.choice(weights)))
            reverse=i>1 and rng.randrange(2)
            if reverse:put(0,0,r,True)
            put(addr[f],0,ONE,mark)
            if not reverse:put(0,0,r,True)
            for s,t in d[1:]:put(u if s==1 else u+s,0,ONE,False)
            m=times(r,d)
            if v:put(0,0,v,True)
            pay=core(d,log_head(m),v)
        cells.append(Position(f,pay,mark))
    pulses,x=scan(tuple(cells))
    cnt['total']+=1
    for s in pulses[1:]:
        if (z:=cells[s.index-1].data) and z.state.n:
            cnt['end']+=1
            if z.state.n>s.value:cnt['big']+=1
    a=evaluate(tuple(cells))
    b=rigid.projection(tuple(q),wt,marks)
    assert a.state==b.state,(j,fmt(tuple(q)),dict((k,fmt(v)) for k,v in wt.items()),marks,a.state,b.state,[(f,z.state if z else None,m) for f,z,m in cells],pulses)
    assert length(a)==length(b)


if __name__=="__main__":
    for j in range(14000):
        test(j)
        if j%1000==0:print(cnt,flush=True)
    print(cnt)
