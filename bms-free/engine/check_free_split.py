"""Construct both direct-edge embeddings on the two actual fundamental streams."""
from collections import Counter
from random import Random
from functools import lru_cache
from free_bms import Row,expand,control,tables,fmt,validate
from free_split import project,cuts
from free_solver import normalize


def links(a,b,image):
    assert len(image)==len(a)+1 and image[0]==0 and image[-1]<=len(b)
    assert all(x<y for x,y in zip(image,image[1:])),(a,b,image)
    for i,c in enumerate(a,1):
        for r,t in enumerate(c):
            assert not t or b[image[i]-1][r]==image[t],(a,b,image,i,r,t)


def tag(z):
    return [None]+[(i,side) for i in range(1,len(z.low)) for side in (0,1)
                   if not side or z.high[i]]


def check_term(p,s,k,d):
    def projection(j):
        return project(expand(p,j),s)
    check_image(p,project(p,s),projection,k,d,control(p[-1])<=s)


def check_image(p,rep,projection,k,d,is_low):
    a=projection(k)
    q=expand(rep.result,k)
    m=control(p[-1])
    if is_low:
        assert a.result==q,(p,s,k,a,q)
        d['equal']+=1
        return
    n=len(p)
    u=p[-1][m-1]
    w=n-u
    tags=tag(rep)[:-1]
    copy=tags[rep.high[u]:]
    for j in range(1,k+1):
        tags.extend((i+j*w,row) for i,row in copy)
    at={t:i for i,t in enumerate(tags)}
    links(a.result,q,[at[t] for t in tag(a)])
    b=projection(2*k+2)
    out={t:i for i,t in enumerate(tag(b))}
    idle=not b.high[u]
    later=not b.high[u+w]
    image=[0]
    for i,row in tags[1:]:
        if (i,row)<(u,1) or not (idle or later):
            t=(i,row)
        else:
            j=(i-u-(not row))//w
            if i==u+j*w and row and ((not j and idle) or (j and later)):
                t=(u+2*j*w+1,0)
            elif i==u and row:
                t=(i,row)
            else:
                t=(i+(j+1 if later else 1)*w,row)
        image.append(out[t])
    links(q,b.result,image)
    d['sandwich']+=1
    d['skip-initial']+=idle
    d['skip-repeat']+=later


@lru_cache(20000)
def answer(p):
    z=normalize(p,budget=0)
    return z.answer if z else None


def check(p,d,deep):
    d['inputs']+=1
    for s in cuts(p):
        d['valid']+=1
        q=project(p,s).result
        validate(q)
        for k in range(4):
            check_term(p,s,k,d)
        if deep and (a:=answer(p)) and (b:=answer(q)):
            assert a==tuple(c+(0,)*(len(p[0])-len(c)) for c in b),(p,s,q,a,b)
            d['ranks']+=1


if __name__=='__main__':
    d=Counter()
    for h,n in [(2,5),(3,4),(4,3),(5,3)]:
        for p in tables(h,n):
            check(p,d,h<=4)
        print(h,n,d,flush=True)
    r=Random(90031)
    for _ in range(14000):
        h=r.randrange(2,10)
        s=r.randrange(1,h)
        n=r.randrange(2,14)
        part=[r.randrange(2) for _ in range(n)]
        p=tuple(tuple(r.choice([0,0]+[i for i in range(1,j) if part[i]==(row<s)])
                      for row in range(h)) for j in range(1,n+1))
        check(p,d,False)
    print('OK',d)
