"""Check certificates on the physical terms without running a rank solver."""
from collections import Counter
from random import Random
from free_bms import expand,fmt,tables
from free_cofinal import prove,erase
from free_activity import last


def descend(p,c,k,limit=None):
    q=expand(p,k,limit=limit)
    z=list(c[:min(len(p)-1,len(q))])
    if len(q)>len(z):
        s=p[-1][1] or p[-1][0]
        block=(c[-1] if p[-1][1] else c[s-1],)+tuple(c[s:-1])
        z.extend((block*k)[:len(q)-len(z)])
    assert len(q)==len(z)
    return q,tuple(z)


def check(p,k,cert):
    _,j,path,t,a,d=cert
    assert j>k
    colors=tuple(i if not f else 0 for i,(f,g) in enumerate(p,1))
    x,xc=descend(p,colors,k)
    y,yc=descend(p,colors,j)
    h=len(x)
    assert y[:h]==x and yc[:h]==xc
    for z,r in enumerate(path):
        assert r>=h
        if not z:
            assert r<=len(y)
            y,yc=y[:r],yc[:r]
        else:
            assert len(y)>h and any(y[-1])
            y,yc=descend(y,yc,1,limit=r)
            assert len(y)==r
    if t:
        assert 0<t<len(p)
        x=erase(x,t)
        assert last(x,(t,))<len(p)
    def addr(i):
        return i if i<a else i+d
    assert addr(len(p))>h and addr(h)==len(y) and d>0
    for i,(f,g) in enumerate(x,1):
        b=addr(i)
        v,w=y[b-1]
        assert not f or v==addr(f)
        assert not g or w==addr(g)
        assert i==t or f or xc[i-1]==yc[b-1]


def test(p,c,k):
    if not any(p[-1]):return
    try:
        v=prove(p,k)
        check(p,k,v)
    except Exception:
        print('BAD',fmt(p),k,flush=True)
        raise
    c[v.kind]+=1
    c['steps']+=len(v.path)
    if v.erased:c['erased']+=1


if __name__=='__main__':
    from sys import argv
    size=int(argv[1]) if len(argv)>1 else 5
    random=int(argv[2]) if len(argv)>2 else 8000
    c=Counter()
    for n in range(2,size+1):
        for p in tables(2,n):
            test(p,c,2)
        print(n,c,flush=True)
    r=Random(36194)
    for _ in range(random):
        n=r.randint(5,23)
        g=r.randrange(1,n)
        p=tuple((r.randrange(i) if r.randrange(2) else 0,r.randrange(i))
                for i in range(1,n))+((r.randrange(g,n),g),)
        test(p,c,r.randint(1,5))
    print('OK',c)
