"""A two-row interval condition weaker than the marked-ancestor rule.

Only ordinary low columns participate in the witnesses for a private leaf.
The original rank is read by the existing tower scanner after a full split.
See free-visible.zh-CN.md.
"""
from __future__ import annotations
from functools import lru_cache
from importlib import import_module
from free_bms import Row,control,expand,fmt,parse,validate
from free_fan import o

tower=import_module("bms-two-row.tower")


def reach(p: Row,t: int,i: int,ordinary=False) -> int:
    """Last visible column in [t,i); the starting point t is visible."""
    b=t
    for j in range(t+1,i):
        c=p[j-1]
        if t<=c[0]<=b and (not ordinary or not any(c[1:])):
            b=j
    return b


def sees(p: Row,t: int,i: int,ordinary=False) -> bool:
    return bool(0<t<=i and (i==t or (
        (not ordinary or not any(p[i-1][1:])) and
        t<=p[i-1][0]<=reach(p,t,i,ordinary))))


def eligible(p: Row) -> bool:
    """First row visible at each higher target, no restriction among high rows."""
    b={}
    for i,c in enumerate(p,1):
        for t in c[1:]:
            if t:
                if t not in b:
                    b[t]=reach(p,t,i)
                if not t<=c[0]<=b[t]:
                    return False
        for t in b:
            if t<=c[0]<=b[t]:
                b[t]=i
    return True


def private(p: Row) -> bool:
    if p and len(p[0])!=2:
        return False
    used={t for c in p for t in c if t}
    return all(not s or (i not in used and sees(p,s,f,True))
               for i,(f,s) in enumerate(p,1))


def split(p: Row,sites=None) -> Row:
    addr=[0]
    q=[]
    for i,(f,g) in enumerate(p,1):
        addr.append(len(q)+1)
        if g and (sites is None or i in sites):
            q.extend(((addr[f],0),(addr[-1],addr[g])))
        else:
            q.append((addr[f],addr[g]))
    return tuple(q)


def match(p: Row,q: Row,addr) -> bool:
    """Test preservation of direct high edges and visible low edges."""
    if len(addr)!=len(p)+1 or addr[0]!=0 or addr[-1]>len(q):
        return False
    if any(x>=y for x,y in zip(addr,addr[1:])):
        return False
    for i,c in enumerate(p,1):
        j=addr[i]
        if c[0] and not sees(q,addr[c[0]],j):
            return False
        if any(t and q[j-1][r]!=addr[t] for r,t in enumerate(c[1:],1)):
            return False
    return True


def follow(p: Row,q: Row,addr,k):
    """One nonempty descent of q matching the k-th term of p.

    Used for checking the comparison proof, not by the scanner.
    """
    assert p and eligible(q) and match(p,q,addr)
    q=q[:addr[-1]]
    c=p[-1]
    m=control(c)
    path=[]
    def head(q):
        path.append(len(q))
        return expand(q,1,limit=len(q))
    while control(q[-1])>m:
        q=head(q)
    if m==1:
        a=addr[c[0]]
        while (t:=q[-1][0])>a:
            r=a
            for j in range(a+1,len(q)):
                if a<=q[j-1][0]<=r:
                    if j>=t:
                        break
                    r=j
            else:
                raise AssertionError((fmt(q),a,t))
            assert a<=q[j-1][0]<t
            path.append(len(q)+j-t)
            q=expand(q,1,limit=path[-1])
            while control(q[-1])>1:
                q=head(q)
        assert q[-1][0]==a
    assert eligible(q)
    v=list(addr[:-1])
    if m:
        u=c[m-1]
        t=addr[u]
        assert q[-1][m-1]==t
        for j in range(1,k+1):
            v.extend(addr[i]+j*(len(q)-t) for i in range(u,len(p)))
    a,b=expand(p,k),expand(q,k)
    assert eligible(b) and match(a,b,v),(fmt(p),fmt(q),fmt(a),fmt(b),v)
    return a,b,v,path


def private_value(q: Row):
    assert private(q)
    return o.encode(tower.Scanner(q,verify=True).value())


@lru_cache(8192)
def solve(p: Row):
    if not p:
        return ()
    if len(p[0])!=2 or not eligible(p):
        return
    return private_value(split(p))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    a=solve(p)
    print(fmt(a) if a is not None else 'OUTSIDE')
