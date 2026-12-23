"""Cross-check epsilon bounds with different materialized slot sizes."""
from collections import Counter
from random import Random
from sys import argv

from free_bms import expand,tables,parse,fmt,turn
from free_small import grade,red_small,small,weak,whole,active,solve,projection,step,ONE,head,log_head,diff
from free_solver import normalize,simple_red
from parents import diagonal,standard
from arithmetic import next_epsilon,plus,exp_omega,translate


c=Counter()
rng=Random(81723)
limits=tuple(map(parse,("00 11","00 11 11","00 11 20","00 11 21","00 11 22")))


def vary(p,limit):
    v=frozenset(i for i,(f,g) in enumerate(p,1) if not g and rng.randrange(3))
    code=grade(p,v,limit)
    red=red_small(p,v,limit)
    rel=weak(p,v,limit)
    assert code!=0 or small(p,v,limit)
    if not red and code==4 and not rel:return
    addr=[0]
    q=[]
    for i,(f,g) in enumerate(p,1):
        t=ONE
        if i in v:
            t=rng.choice([head(expand(limit,1)),head(expand(limit,2)),parse("00 10 20"),ONE])
        assert t<limit and standard(t)
        a=len(q)+1
        addr.append(a)
        q.append((addr[f],addr[g]))
        q.extend(translate(t[1:],a-1))
    q=tuple(q)
    n=whole(q)
    if n:
        c["materialized"]+=1
        c[code]+=1
        u=exp_omega(plus(limit,limit),2)
        actual=0 if n<limit else 1 if n==limit else 2 if n<u else 3 if n==u else 4
        assert actual<=code,(p,v,limit,q,n,actual,code)
        if rel and (b:=whole(q[:addr[-1]-1])) is not None:
            assert diff(b,n)<=limit,(p,v,limit,q,n)
            c["relative"]+=1
    if red and (x:=projection(q,{1})):
        assert x<limit,(p,v,limit,q,x)
        c["red"]+=1


def check(p,probe=False):
    c["p"]+=1
    if probe:vary(p,rng.choice(limits))
    v=normalize(p[:-1],budget=0)
    if not v or not (x:=simple_red(p[:-1],v.answer)):return
    s=normalize(p,budget=0)
    if not s:return
    y=simple_red(p,s.answer)
    if not y or y<=x:return
    result=active(p,v.answer,x,y)
    if result:
        assert result[:2]==(s.answer,y),(p,v,x,s,y,result)
        c[result[-1]]+=1
    if (z:=step(p,x,projection)) and z.answer:
        assert z.answer==y,(p,x,y,z)
        if result:c["both"]+=1


if __name__=="__main__":
    full="--full" in argv
    for n in range(2,6 if full else 5):
        for j,p in enumerate(tables(2,n)):
            check(p,n<=4 or j%4==0)
        print(n,c,flush=True)
    for i in range(14000 if full else 1200):
        p=tuple(tuple(rng.choices(range(j+1),k=2)) for j in range(rng.randrange(3,8)))
        check(p,True)
        if i%2000==1999:print(i+1,c,flush=True)
    for arg in argv[1:]:
        if arg.startswith("--"):continue
        for line in open(arg):
            p=parse(line)
            v=normalize(p[:-1])
            if not v or not (x:=simple_red(p[:-1],v.answer)):continue
            hit=solve(p,v.answer,x)
            if not hit:continue
            n,y,reason=hit
            assert standard(n) and n>=y and n>v.answer
            c["new "+reason]+=1
            for j in (1,2):
                if (s:=normalize(expand(p,j),budget=0)):
                    assert s.answer<n,(p,n,j,s)
                    c["term"]+=1
            if (s:=normalize(turn(p),budget=0)):
                assert s.answer==n,(p,n,s)
                c["turned"]+=1
    print("OK",c)
