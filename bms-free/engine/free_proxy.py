"""Rank upper bounds when only the bottom row may cross a split.

Partition rows 2..h into groups with disjoint target sets. A column
accessed from above has a proxy with a low edge to all lower groups.
See free-proxy.zh-CN.md. All row and column indices are 1-based in the
public interface. Group numbers in the witness are 0-based.
"""
from __future__ import annotations
from dataclasses import dataclass
from free_bms import Row,control,expand,parse,fmt,validate


def cuts(p: Row):
    for s in range(2,len(p[0]) if p else 0):
        lo={t for c in p for t in c[1:s] if t}
        up={t for c in p for t in c[s:] if t}
        if not lo&up:
            yield s


def width(p: Row):
    if not p:
        return 0
    edges=(1,*cuts(p),len(p[0]))
    return max(b-a+1 for a,b in zip(edges,edges[1:]))


def block(edges,m):
    return sum(m>u for u in edges[1:-1])


@dataclass(frozen=True)
class Bound:
    p: Row
    q: Row
    edges: tuple[int,...]
    d: tuple[tuple[int,...],...]  # slots of each column
    owner: tuple[int,...]         # group used for its visible address

    @property
    def w(self):
        return tuple(a[b] for a,b in zip(self.d,self.owner))

    def check(self):
        if not self.p:
            return
        p,q,e,d,b,w=self.p,self.q,self.edges,self.d,self.owner,self.w
        h=validate(p)
        r=validate(q)
        assert r==max(v-u+1 for u,v in zip(e,e[1:])) and e[0]==1 and e[-1]==h
        assert len(d)==len(w)==len(p)+1 and w[0]==0
        pos=0
        active=set()
        hidden=set()
        for i,c in enumerate(p,1):
            a=d[i]
            assert 0<=b[i]<len(a)<len(e) and 1<=a[0] and pos<w[i]<=a[-1]<=len(q)
            assert all(y>x for x,y in zip(a,a[1:]))
            assert not any(c[e[len(a)]:])
            for j,z in enumerate(a):
                u,v=e[j:j+2]
                f=a[j-1] if j else w[c[0]]
                assert q[z-1]==(f,)+tuple(w[t] for t in c[u:v])+(0,)*(r-1-v+u)
                assert all(b[t]==j for t in c[u:v] if t)
            active.update(a[b[i]:])
            hidden.update(a[:b[i]])
            pos=a[-1]
        assert not active&hidden

    def expose(self):
        """Move an inactive terminal proxy down to its next stored vector."""
        p,q,e,d,b=self.p,self.q,self.edges,self.d,self.owner
        if b[-1]<=block(e,control(p[-1])):
            return self
        j=b[-1]
        a=d[-1][j]
        z=expand(q[:a],1,limit=a)
        return Bound(p,z,e,d[:-1]+(d[-1][:j-1]+(a,),),b[:-1]+(j-1,))

    def step(self,k: int):
        """Follow a chosen expansion of p by strictly descending q."""
        z=self
        while (x:=z.expose()) is not z:
            z=x
        p,q,e,d,b,w=z.p,z.q,z.edges,z.d,z.owner,z.w
        m=control(p[-1])
        g=block(e,m)
        end=d[-1][g]
        a,c=expand(p,k),expand(q[:end],k)
        dd,bb=list(d[:-1]),list(b[:-1])
        if m:
            u=p[-1][m-1]
            t=w[u]
            width=end-t
            assert width>0
            def shift(h,j):
                return tuple(x+width*j if x>=t else x for x in h)
            for j in range(1,k+1):
                for i in range(u,len(p)):
                    slots=shift(d[i],j)
                    if i==u and g:
                        # Lower slots come from the preceding copy.
                        slots=shift(d[-1][:g],j-1)+slots[g:]
                    dd.append(slots)
                    bb.append(b[i])
        return Bound(a,c,e,tuple(dd),tuple(bb))


def project(p: Row,s=None):
    h=validate(p)
    if h<2:
        raise ValueError('need at least two rows')
    chosen=tuple(cuts(p)) if s is None else (s,) if type(s) is int else tuple(s)
    if chosen!=tuple(i for i in cuts(p) if i in chosen):
        raise ValueError('need ordered cuts with disjoint targets outside row 1')
    e=(1,*chosen,h)
    r=max(v-u+1 for u,v in zip(e,e[1:]))
    b=[0]*(len(p)+1)
    for c in p:
        for j,t in enumerate(c[1:],2):
            if t:
                b[t]=block(e,j)
    d,w,q=[(0,)],[0],[]
    for i,c in enumerate(p,1):
        a=[]
        for j in range(max(block(e,control(c)),b[i])+1):
            u,v=e[j:j+2]
            f=a[j-1] if j else w[c[0]]
            a.append(len(q)+1)
            q.append((f,)+tuple(w[t] for t in c[u:v])+(0,)*(r-1-v+u))
        d.append(tuple(a))
        w.append(a[b[i]])
    return Bound(p,tuple(q),e,tuple(d),tuple(b))


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    print('rank at most that of a table of height',width(p))
    if list(cuts(p)):
        v=project(p)
        v.check()
        print('cuts',v.edges[1:-1],fmt(v.q))
