"""Compare the threshold-free tick count with explicit conditional words."""
from collections import Counter
from random import Random

from free_events import (EMPTY,MARK,TICK,W,atom,query,join,copies,count,Z,M,
                         close,data)
from free_fan_length import ONE
from free_low_prefix import Low,TICK as K,Limit,log_head,omega,plus
from free_separate import diff
from parents import diagonal


def run(trials=3000):
    c=Counter()
    rng=Random(8156)
    weights=(W,omega(W),diagonal(2,2))
    for _ in range(trials):
        b=rng.randrange(3,9)
        u=Low()
        cells=[]
        old=((),())

        def put(i,t,delta=False):
            nonlocal old
            cells.append((i,t))
            frame={}
            for k in range(1,b):
                if q:=count(t,M if k==1 else k):
                    frame[k]=Limit(log_head(q))
            z=count(t,Z)
            for k in range(2,b):z=max(z,count(t,query(k)))
            if z:frame[K]=Limit(log_head(z))
            out=u.feed(frame,None if delta else i)
            a=data(close(cells))
            inc=tuple(diff(r,s) for r,s in zip(old,a))
            expected=tuple(out[k].exp().value if k in out else () for k in (1,K))
            assert inc==expected,(i,frame,out,inc,expected)
            old=a
            c['groups']+=1
            if z and K not in out:c['dead']+=1
            if not z and K in out:c['regenerated']+=1

        def command(k):
            return atom(k) if k>1 else MARK if k else EMPTY

        for i in range(2,b):
            k=rng.randrange(i)
            put(i,copies(command(k),rng.choice((ONE,ONE,W))))
        for i in range(b,b+rng.randrange(1,6)):
            t=EMPTY
            single=i>b and rng.randrange(4)==0
            for _ in range(1 if single else rng.randrange(1,5)):
                k=rng.randrange(1,b)
                body=command(k) if single else copies(command(k),rng.choice(weights))
                if not single and rng.randrange(2):
                    body=join(body,TICK if k==1 else atom(query(k)))
                t=join(t,body)
            if i>b and not single:t=copies(t,rng.choice(weights))
            if i==b:
                # One simultaneous input with at most one delayed test.
                targets=[rng.randrange(1,b) for _ in range(1+rng.randrange(3))]
                body=EMPTY
                for k in targets:body=join(body,command(k))
                q=min(targets)
                t=join(copies(body,rng.choice(weights)),TICK if q==1 else atom(query(q)))
            put(i,t,True)
        c['trials']+=1
        if c['trials']%1000==0:print(c,flush=True)
    print('OK',c)


if __name__=='__main__':
    from sys import argv
    run(*map(int,argv[1:]))
