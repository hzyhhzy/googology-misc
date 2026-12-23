"""Check translation, true terms, and the two embeddings of the fixed point proof."""
from collections import Counter
from random import Random
from functools import lru_cache
from free_bms import expand,turn,tables,validate,marked,fmt,parse
from free_shield import K,G,O,translate
from free_solver import normalize,marked_nf
from parents import standard
import free_shield as F


@lru_cache(10000)
def old(p):
    if z:=normalize(p,budget=0):
        return z.answer


def thin(p,q,positions):
    assert len(positions)==len(p)+1 and positions[0]==0
    for i,c in enumerate(p,1):
        assert positions[i]>positions[i-1]
        d=q[positions[i]-1]
        assert all(not x or positions[x]==y for x,y in zip(c,d)),(p,q,positions)


def middle(a,r,d):
    # At each successor position of the relative word the surviving
    # portion before the final letter is the same on both sides.
    b=len(a)+1
    u=tuple(tuple(r.randrange(i+1) for _ in range(3)) for i in range(r.randrange(5)))
    letters=tuple((x+b,0,0) if (x:=r.randrange(i+1)) else K for i in range(len(u)))
    p=a+letters+(K,)
    q=a+(G,)+tuple(tuple(x+(1 if x>1 else b-1) if x else 0 for x in c) for c in p[b-1:])
    t=turn(p)
    thin(q,t,[*range(b),len(p),*range(len(p)+b-1,len(t)+1)])
    v=a+(G,)+tuple(tuple(x+b-1 if x else 0 for x in c) for c in p[1:])
    thin(p,v,[0,*range(b,len(v)+1)])
    d['embeddings']+=2


def separate(p):
    targets={c[0] for c in p}
    q=[]
    pos=[0]
    for i,c in enumerate(p,1):
        v=tuple(pos[x] for x in c)
        if i in targets and i>2 and p[i-2]==K and c==(i-1,0,1):
            q.append(v)
        q.append(v)
        pos.append(len(q))
    return tuple(q)


def check(p,d,r,deep):
    q=translate(p)
    if q is None:
        return
    d['accepted']+=1
    validate(q)
    assert marked(q)
    n=marked_nf(q)
    assert standard(n)
    if deep and (m:=old(p)):
        assert m==n,(fmt(p),fmt(m),fmt(n),fmt(q))
        d['old']+=1
    if len(p)==1:
        return
    per=p[-2]==K and p[-1]==(len(p)-1,0,len(p)-1)
    if per:
        d['periods']+=1
    last=()
    for j in range(5 if deep else 3):
        t=expand(p,j)
        a=translate(t)
        if per and j>=2:
            assert a==expand(q,j-1),(fmt(p),j,fmt(a),fmt(q))
            d['cofinal']+=1
        if p[-1][1:]==(0,0) and p[-1][0]>1:
            # In the core induction later entries to a partner were separated
            # already. Their extra copies may become redundant after the cut.
            s=separate(p)
            assert translate(s)==q
            u=translate(expand(s,j))
            assert u==expand(q,j),(fmt(p),fmt(t),fmt(q),fmt(u))
            assert marked_nf(a)<=marked_nf(u),(fmt(p),fmt(u),fmt(a))
            if s!=p:
                w=translate(expand(p,j+1))
                assert marked_nf(u)<=marked_nf(w),(fmt(p),fmt(u),fmt(w))
                d['separated']+=1
            d['low-copies']+=1
        m=marked_nf(a) if a else None
        if deep and len(t)<=8 and (v:=old(t)):
            assert not m or m==v,(fmt(t),fmt(m),fmt(v))
            d['old-term']+=1
            m=v
        if m:
            assert last<m<n,(fmt(p),fmt(t),j,fmt(m),fmt(n))
            d['terms']+=1
            last=m
    if len(p)>2:
        middle(p[:-2],r,d)


def family(r):
    a=[O]
    for _ in range(r.randrange(5)):
        u=len(a)+1
        v=r.randrange(5)
        if v==0:
            a.append(G)
        elif v<=2:
            a.extend((K,(u,0,1)))
        else:
            a.append((r.randrange(1,u),0,r.randrange(2)))
    b=len(a)+1
    if r.randrange(2):
        a.extend((K,(b,0,b)))
    else:
        a.extend((K,(b,0,1),(b+1,0,r.randrange(2))))
    return tuple(a)


if __name__=='__main__':
    F.translate=lambda *args:None
    d=Counter()
    r=Random(2204)
    for n in (2,3,4):
        for p in tables(3,n):
            check(p,d,r,True)
    assert marked_nf(translate(parse('000 111 202')))==parse('000 111 210 110 444 510 410 770')
    print('small',d,flush=True)
    for i in range(1600):
        check(family(r),d,r,i%17==0)
    print('OK',d)
