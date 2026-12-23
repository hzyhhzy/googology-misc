"""Rising chains with an arbitrary low terminal. See ordinary-chain.zh-CN.md.

All internal inputs and outputs are ordinary parent addresses. Column queries
are one-based. The width and a single column never require a full expansion.
"""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, Column, control, depths, natural, validate, standard
from ordinary_repeat import same
from ordinary_order import canonical


class Chain(NamedTuple):
    h:int
    ds:tuple[int,...]         # d_0 = 0, d_1 < ... < d_t
    b:tuple[int,...]          # counts of references to a_0,...,a_t in X
    size:tuple[int,...]       # output lengths INCLUDING the anchor, by level

    @property
    def width(self):
        return self.size[1]

    @property
    def t(self):
        return len(self.ds)-1

    def input(self):
        p=tuple(same(j,d,self.h) for j,d in enumerate(self.ds))
        x=tuple(i+1 for i in range(self.t,-1,-1) for _ in range(self.b[i]))
        return p+(x+(0,)*(self.h-len(x)),)

    def split(self,j):
        return self.size[j]>self.size[j+1]

    def column(self,i:int,*,numeric=False) -> Column:
        if not 1<=i<=self.width:raise IndexError('column outside the normal form')
        h=self.h
        zero=(0,)*h
        if i==1:return zero
        a=1
        tail=(1,)*self.b[0]
        end=self.t
        active={1:zero}
        def head(j):
            if numeric:
                return tuple(x+1 if r<self.ds[j] else 0 for r,x in enumerate(active[a]))
            return same(a,self.ds[j],h)
        for j in range(1,end):
            if not self.split(j):
                tail=(a,)*self.b[j]+tail
                continue
            v=a+self.size[j+1]
            if i==v:return head(j)
            if i<v:
                tail=(a,)*(self.b[j]+bool(tail))
            else:
                if numeric:active[v]=head(j)
                a=v
                tail=(a,)*self.b[j]+tail
        if i==a+1:return head(end)
        assert i==a+2
        x=(a+1,)*self.b[end]+tail
        if numeric:
            active[a+1]=head(end)
            x=tuple(1+active[y][r] for r,y in enumerate(x))
        return x+(0,)*(h-len(x))

    def columns(self):
        """Stream the parent-address output using a stack of depth at most t."""
        yield (0,)*self.h
        stack=[(1,1,(1,)*self.b[0])]
        while stack:
            j,a,tail=stack.pop()
            if j<0:
                yield same(a,self.ds[-j],self.h)
            elif j==self.t:
                yield same(a,self.ds[j],self.h)
                x=(a+1,)*self.b[j]+tail
                yield x+(0,)*(self.h-len(x))
            elif self.split(j):
                v=a+self.size[j+1]
                stack.append((j+1,v,(v,)*self.b[j]+tail))
                stack.append((-j,a,()))
                stack.append((j+1,a,(a,)*(self.b[j]+bool(tail))))
            else:
                stack.append((j+1,a,(a,)*self.b[j]+tail))

    def materialize(self,*,check=False):
        q=tuple(self.columns())
        assert len(q)==self.width
        if check:
            assert natural(depths(q))==q and standard(q) and canonical(q)
            for i,x in enumerate(depths(q),1):
                assert self.column(i)==q[i-1] and self.column(i,numeric=True)==x
        return q

    def replay(self,k=2):
        """Independently regenerate the elementary equalities in the full context."""
        import ordinary_copies as cp
        import ordinary_shadow as sh
        import ordinary_promote as pp
        p=self.input()
        assert parse_chain(p)==self
        tasks=[(1,1)]
        while tasks:
            j,a=tasks.pop()
            if j==self.t:continue
            e=a+self.t-j+2
            x=p[e-1]
            m=control(x)
            r=[v for v in x if 0<v<=a]
            d=self.ds[j]
            if self.split(j):
                f=x.index(a)+1 if r else m
                assert (r and r[0]==a and len(r)>=2) or (not r and x[m-1]==a+1)
                w=next(z for z in pp.transfers(p,issue=(d,a,a+1))
                       if z.stop==e and z.hit==f)
                assert w.check(p,k=k)
                p=w.apply(p)
                tasks.append((j+1,a+self.size[j+1]))
                tasks.append((j+1,a))
                continue
            q=p[:e]
            if r==[a]:
                z=cp.projected(q)
                assert z and z.a==a and z.f==z.m and z.verify(k)
                u=z.result+cp.relative(p[e:],e+1,e)
                if e<len(p):assert cp.InContext(z,u).verify(p,k)
            else:
                assert a not in x and (r or a+1 not in x)
                z=sh.shadow(q,a,a+1,d)
                assert z and z.check(q,k)
                u=z.result+cp.relative(p[e:],e+1,e)
                if e<len(p):assert sh.Context(z,e,u).check(p,k)
            assert len(u)==len(p)-1
            p=u
            tasks.append((j+1,a))
        assert p==self.materialize(check=True)
        return True


def make(h,ds,b):
    ds=(0,)+tuple(ds)
    b=tuple(b)
    t=len(ds)-1
    if (t<1 or len(b)!=len(ds) or not b[-1] or min(b)<0 or
        any(i>=j for i,j in zip(ds,ds[1:])) or ds[-1]>h or sum(b)>ds[1]):
        raise ValueError('need 0<m<=d1<...<dt<=h, b_t>0 and nonnegative counts')
    mask=[False]*(t+1)
    total=0
    for j in range(1,t):
        total+=b[j-1]
        mask[j]=bool((total==0 and b[j]) or (total>=2 and b[j-1]))
    size=[0]*(t+1)
    size[t]=3
    for j in range(t-1,0,-1):
        size[j]=size[j+1]*(1+mask[j])
    return Chain(h,ds,b,tuple(size))


def parse_chain(p:Row):
    if len(p)<3 or any(p[0]) or p[-1][0]!=len(p)-1:return
    h=len(p[0])
    ds=[]
    for j,c in enumerate(p[1:-1],1):
        r=control(c)
        if c!=same(j,r,h) or not r or ds and ds[-1]>=r:return
        ds.append(r)
    m=control(p[-1])
    if m>ds[0] or any(x<y for x,y in zip(p[-1],p[-1][1:])):return
    b=[0]*(len(p)-1)
    for v in p[-1][:m]:b[v-1]+=1
    return make(h,ds,b)


def example(n:int):
    """The sharp family in this class, with n columns and 2n-5 rows."""
    t=n-2
    if t<2:raise ValueError('need width at least four')
    b=(0,1,1) if t==2 else (0,2)+(1,)*(t-3)+(0,1)
    return make(2*t-1,range(t,2*t),b)


if __name__=='__main__':
    from argparse import ArgumentParser
    from parents import matrix_text as fmt
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int,help='number of input columns in the example family')
    ap.add_argument('--column',type=int,help='one-based column of the output')
    ap.add_argument('--parents',action='store_true')
    ap.add_argument('--verify',action='store_true',help='replay the full proof, for small examples')
    args=ap.parse_args()
    c=example(args.n)
    print('height',c.h,'input',args.n,'output',c.width)
    if args.n<=22:print('input',fmt(c.input() if args.parents else depths(c.input())))
    if args.column is not None:
        print('column',args.column,fmt((c.column(args.column,numeric=not args.parents),)))
    if args.verify:
        assert c.replay()
        print('verified')
