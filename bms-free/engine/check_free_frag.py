"""Verify direct-edge embeddings for the adaptive split, including inherited variants."""
from collections import Counter
from random import Random
from free_bms import tables,validate,control,expand,marked,fmt
from free_frag import schedule
from check_free_split import answer,links


def step(z,p,states,k,count):
    rep=z.view(p,states)
    a=z.view(*z.step(p,states,k))
    q=expand(rep.result,k)
    m=control(p[-1])
    count['terms']+=1
    if not m:
        assert q==a.result
        return
    n=len(p)
    u=p[-1][m-1]
    w=n-u
    tags=list(rep.name[:-1])
    copy=tags[rep.anchor[u]:]
    for j in range(1,k+1):
        tags.extend((i+j*w,t) for i,t in copy)
    at={t:i for i,t in enumerate(tags)}
    links(a.result,q,[at[t] for t in a.name])
    b=z.view(*z.step(p,states,2*k+2))
    out={t:i for i,t in enumerate(b.name)}
    d=copy[0]
    def shift(t,j):
        return (t[0]+j*w,t[1])
    idle=d not in out
    later=shift(d,1) not in out
    image=list(range(rep.anchor[u]))
    for j in range(k+1):
        if not j and not idle:
            image.append(out[d])
        elif later:
            image.append(out[shift(copy[1],2*j)])
        elif not j:
            image.append(out[copy[1] if len(copy)>1 else shift(d,1)])
        else:
            image.append(out[shift(d,j+idle)])
        i=2*j+1 if later else j+idle
        image.extend(out[shift(t,i)] for t in copy[1:])
    links(q,b.result,image)
    count['skip-initial']+=idle
    count['skip-repeat']+=later
    count['empty-tail']+=len(copy)==1
    count['strict']+=a.result!=q


def check(p,d,deep,rng=None):
    h=len(p[0])
    ex=[] if rng is None else [(i,s) for i in range(1,len(p)+1) for s in range(1,h)
                                if rng.randrange(3)==0]
    z=schedule(p,fuse=ex)
    if rng is None:
        a=schedule(p,fuse=ex,exact=True)
        assert all(d<=z.rows[e] for e,d in a.rows.items())
        if a.rows!=z.rows:
            for k in range(3):
                step(a,p,a.initial,k,d)
            d['refined']+=1
    view=z.view()
    q=view.result
    validate(q)
    d['inputs']+=1
    d['lower']+=len(q[0])<h
    d['marked-new']+=marked(q) and not marked(p)
    if deep and q!=p and (a:=answer(p)) and (b:=answer(q)):
        assert a==tuple(c+(0,)*(h-len(c)) for c in b),(p,q,a,b)
        d['cross-check']+=1
    states=z.initial
    for _ in range(4 if rng is not None else 1):
        if not p or len(p)>45:
            break
        for k in range(3):
            step(z,p,states,k,d)
        if rng:
            p,states=z.step(p,states,rng.randrange(3))


if __name__=='__main__':
    d=Counter()
    for h,n in [(2,5),(3,4),(4,3),(5,3)]:
        for p in tables(h,n):
            check(p,d,h<=4)
        print(h,n,d,flush=True)
    r=Random(113)
    for _ in range(6000):
        h=r.randrange(2,10)
        n=r.randrange(2,15)
        p=tuple(tuple(r.randrange(i) if r.randrange(5) else 0 for s in range(h))
                for i in range(1,n+1))
        check(p,d,False,r)
    print('OK',d)
