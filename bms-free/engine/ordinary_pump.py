"""Finite, prefix-relative certificates for all terms of a basic sequence.

See ordinary-pump.zh-CN.md. The soundness proof uses only marked copies,
transport of a literal descent, and a same-row ancestor embedding.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import (Row, chain, control, covers, depths, expand, lower,
                     natural, validate)
from ordinary_copies import relative
from ordinary_siblings import reaches


def cut(p: Row):
    if not p:
        return 0
    m=control(p[-1])
    return p[-1][m-1] if m else 0


def anchor(b:int,last:int):
    return tuple(range(1,b))+(last,)


class Pump(NamedTuple):
    goal:Row
    image:tuple[int,...]

    def span(self,q: Row):
        b=cut(q)
        gap=len(q)-b
        return (len(self.goal)-b+gap)//gap

    def check(self,p: Row,q: Row,*,literal=False):
        """All hypotheses, without unrolling a single inductive step."""
        z,im=self
        a,b=cut(p),cut(q)
        if not (a and b and len(im)==len(p) and im[a-1]==b):
            return False
        f=expand(q,1)
        if len(z)<=len(f) or z[:len(f)]!=f or not b<=cut(z)<=len(q):
            return False
        try:
            validate(z)
        except ValueError:
            return False
        dest=len(z)+len(q)-cut(z)
        if im[-1]!=dest:
            return False
        u=expand(z,1,limit=dest)
        if not covers(q[:b],u,anchor(b,dest)):
            return False
        if not covers(lower(p),u,im):
            return False
        big=expand(q,self.span(q))
        return z==big or reaches(big,z,verify=literal)

    def replay(self,p: Row,q: Row,k=2):
        """Verify the construction for P[k] <= Q[(k+1)*span], for any given k."""
        assert self.check(p,q,literal=True)
        z,im=self
        a,b=cut(p),cut(q)
        f=expand(q,1)
        d=self.span(q)
        gap=len(q)-b
        current=expand(q,(k+1)*d)
        i=b
        pos=list(im[:a-1])
        for j in range(k+1):
            # Lift the fixed prefix F through the latest seam, with n
            # extra periods inserted just after it and before the goal.
            n=(k-j)*d
            shift=i-b
            fixed=shift+len(f)
            extra=n*gap
            at=tuple(range(1,b))+tuple(range(i,fixed+1))
            assert covers(f,current[:fixed],at)
            remap=at+tuple(range(fixed+extra+1,len(current)+1))
            assert covers(expand(q,d),current,remap)
            # Discard the extra references in the tail by this embedding.
            suffix=relative(expand(q,d)[len(f):],b,i)
            suffix=relative(suffix,fixed+1,fixed+extra+1)
            start=current[:fixed+extra]+suffix
            validate(start)
            assert covers(start,current,range(1,len(current)+1))
            # Transport the literal descent with the enlarged prefix.
            moved=relative(relative(z[len(f):],b,i),fixed+1,fixed+extra+1)
            lifted=start[:fixed+extra]+moved
            validate(lifted)
            assert covers(z,lifted,at+tuple(range(fixed+extra+1,len(lifted)+1)))
            assert cut(lifted)==cut(z)+shift
            dest=len(lifted)+len(q)-cut(z)
            current=expand(lifted,1)[:dest+gap*(n+1)-1]
            def index(v):
                return v if v<b else v+shift+extra*int(v>len(f))
            pos.extend(index(v) for v in im[a-1:-1])
            core=expand(z,1,limit=im[-1])
            assert covers(core,current,tuple(index(v) for v in range(1,len(core)+1)))
            assert covers(q[:b],current,anchor(b,dest))
            assert current[dest:]==relative(expand(q,n)[b:],b,dest)
            i=dest
        assert covers(expand(p,k),current,tuple(pos))
        return True

def search(p: Row,q: Row,*,nodes=500,extra=0):
    """A bounded search for a finite certificate, never for a bound on rank."""
    a,b=cut(p),cut(q)
    if not a or not b or a>b or len(p[0])!=len(q[0]):
        return
    if not covers(p[:a],q[:b],anchor(a,b)):
        return
    n=len(p)
    h=len(p[0])
    f=expand(q,1)
    m=len(q)
    limit=len(f)+n-a+extra
    start=expand(q,n-a+extra+1,limit=limit)
    im=[0]+list(anchor(a,b))
    budget=0

    def fit(r,i,t):
        return all(not y or im[y] in chain(r,t,j) for j,y in enumerate(p[i-1]))

    def complete(v):
        nonlocal budget
        budget-=1
        c=v[-1]
        for j,y in enumerate(c):
            if y<root:
                break
            if root not in chain(v,len(v),j):
                continue
            g=c[:j]+(root,)+(0,)*(h-j-1)
            z=v[:-1]+(g,)
            pos=tuple(im[1:])+tuple(range(len(v),len(v)+remaining+1))
            if not covers(lower(p),expand(z,1,limit=pos[-1]),pos):
                continue
            proof=Pump(z,pos)
            if proof.check(p,q):
                return proof

    def direct():
        # Try the unchanged prefix followed by the start of a fresh copy.
        # For a terminal cut in that prefix this often suffices by itself.
        nonlocal budget, im
        for stop in range(min(n-remaining-1,m-1),a-1,-1):
            last=len(f)+n-remaining-stop
            if last>len(start) or p[:stop]!=q[:stop]:
                continue
            im=[0]+list(range(1,stop+1))+list(range(len(f)+1,last))
            v=start[:last]
            if any(not fit(v,t,im[t]) for t in range(stop+1,n-remaining)):
                continue
            got=complete(v)
            if got:
                return got
        im=[0]+list(anchor(a,b))

    def rebuild():
        # A later seam can first rebuild the omitted branch by returning
        # to an ancestor of the last common column. Use literal paths only.
        nonlocal im
        if prefix+1>=n-remaining:
            return
        r=prefix
        last=len(f)+n-remaining-r
        im=[0]+list(range(1,r+1))+list(range(len(f)+1,last))
        y=start[len(f)]
        for j,u in enumerate(p[r]):
            if u!=r:
                break
        else:
            j=h
        if not j or j==h or not q[r-1][j]:
            return
        c=q[r-1][j]
        if c not in chain(start,len(f)+1,j):
            return
        z=expand(f+(y[:j]+(c,)+(0,)*(h-j-1),),n,limit=last)
        if len(z)==last and all(fit(z,i,im[i]) for i in range(r+1,n-remaining)):
            return complete(z)

    def more(i,t,z,left):
        nonlocal budget
        if budget<1 or t>len(z):
            return
        if i==n-remaining:
            t=max(t,len(f)+1)
            for k in range(t,min(t+left+1,len(z)+1)):
                v=z[:k]
                while budget>0 and len(v)==k and v[-1][0]>=root:
                    got=complete(v)
                    if got:
                        return got
                    v=lower(v)
            return
        req=tuple(im[y] for y in p[i-1])
        if t<=len(f):
            for e in range(t,len(f)+1):
                if budget<1:
                    return
                if fit(z,i,e):
                    budget-=1
                    im.append(e)
                    got=more(i+1,e+1,z,left)
                    if got:
                        return got
                    im.pop()
            t=len(f)+1
        for e in range(t,min(t+left+1,len(z)+1)):
            u=z
            while budget>0 and len(u)>=e and u[e-1]>=req:
                budget-=1
                if fit(u,i,e):
                    im.append(e)
                    got=more(i+1,e+1,u,left+t-e)
                    if got:
                        return got
                    im.pop()
                if not u[e-1][0]:
                    break
                u=expand(u[:e],limit,limit=limit)

    prefix=a
    if a==b:
        while prefix<min(n-1,m-1) and p[prefix]==q[prefix]:
            prefix+=1
    for remaining in range(min(m-b,n-a-1)+1):
        budget=nodes
        root=m-remaining
        result=direct() if a==b else None
        if result:
            return result
        if a==b and prefix>a and prefix<n-remaining:
            result=rebuild()
            if result:
                return result
            im=list(range(prefix+1))
            budget=nodes
            result=more(prefix+1,len(f)+1,start,extra)
            if result:
                return result
            im=[0]+list(anchor(a,b))
        budget=nodes
        result=more(a+1,b+1,start,extra)
        if result:
            return result


def drop(p: Row,start: int,stop: int):
    """Omit [start,stop) and use the first retained ancestor in each row."""
    def before(y,j):
        while start<=y<stop:
            y=p[y-1][j]
        return y-(stop-start) if y>=stop else y
    return p[:start-1]+tuple(tuple(before(y,j) for j,y in enumerate(c))
                          for c in p[stop-1:])


def collapses(p: Row,*,nodes=60):
    """Try dropping one interval. Every proposed lower bound is a cover."""
    n=len(p)
    a=cut(p)
    if not a or a>=n-1:
        return
    seen=set()
    for start in range(a+1,n):
        for stop in range(n,start,-1):
            q=drop(p,start,stop)
            if q<=p or q in seen or cut(q)!=a:
                continue
            seen.add(q)
            im=tuple(range(1,start))+tuple(range(stop,n+1))
            if natural(depths(q))!=q or not covers(q,p,im):
                continue
            proof=search(p,q,nodes=nodes)
            if proof:
                yield proof,q

def tail_match(p: Row,q: Row):
    """Align a later copy at the last column of q; reuse p's actual suffix."""
    a=cut(q)
    b=len(q)
    m=control(p[-1])
    if not a or cut(p)!=a or m<2 or b>=len(p):
        return
    w=b-a
    im=tuple(range(1,b))+tuple(range(b+w,len(p)+w+1))
    f=expand(q,1)
    body=relative(p[b:-1],b,b+w)
    v=relative(p[-1:],b,b+w)[0]
    r=sum(y>=b for y in p[-1])
    if r>=m-1:return
    for d in sorted({a}|{y for y in p[b-1] if y>a}):
        tail=relative(p[b-1:b],d,d+w)+body
        for j in range(r+1,m):
            g=v[:j-1]+(b,)+(0,)*(len(v)-j)
            z=f+tail+(g,)
            proof=Pump(z,im)
            if proof.check(p,q):
                return proof


def raises(p: Row,*,nodes=0):
    """Try lifting the terminal high suffix of p to a previous column b."""
    from ordinary_bridge import candidate
    if len(p)<4 or control(p[-1])<2:return
    for b in chain(p,len(p),0):
        if b<=cut(p):break
        pair=candidate(p,b,len(p))
        if not pair:continue
        q=pair[0]
        if natural(depths(q))!=q or not covers(q,p,tuple(range(1,b))+(len(p),)):
            continue
        proof=tail_match(p,q)
        if proof is None and nodes:
            proof=search(p,q,nodes=nodes)
        if proof:
            yield proof,q
