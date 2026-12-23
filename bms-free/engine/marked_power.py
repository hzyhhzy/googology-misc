"""Power of a projected forest at a non-nearest last edge.

See marked-power.zh-CN.md. A lower bound works for every repetition count.
For equality a separate boundary-preserving upper certificate is required.
"""
from __future__ import annotations

from typing import NamedTuple
from parents import (Row, parse, matrix_text, chain, control, lower, expand,
                     relative, validate, standard, covers)
from marked_block import rooted, sealed
from marked_high import Skip, skip
from marked_return import Match, plug, upper
from marked_spans import connected, fence, repeat


def project_test(small:Row, big:Row, a:int, v:int, s:int, ids:tuple[int,...],
                 k:int|None=None):
    """Last control s at a is exempt, while the image of a itself is v."""
    pos=(*range(1,a),v,*ids)
    if (len(pos)!=len(small) or not ids or ids[-1]!=len(big)
            or control(small[-1])!=s or control(big[-1])!=s
            or big[-1][s-1]!=a or small[-1][s-1]!=a
            or any(a not in chain(big,v,j) for j in range(s-1))):
        return False
    core=small[:-1]+(small[-1][:s-1]+(0,)*(len(small[0])-s+1),)
    if not covers(core,big,pos):
        return False
    if k is not None:
        validate(small)
        validate(big)
        image=list(range(1,a))
        for i in range(k+1):
            image.extend(w+i*(len(big)-a) for w in pos[a-1:-1])
        assert covers(expand(small,k),expand(big,k),image)
    return True


def trim(p:Row,end:int,s:int,u:int):
    """First s-1 rows stay. Weaken the last positive row to u and stop."""
    return p[:end-1]+(p[end-1][:s-1]+(u,)+(0,)*(len(p[0])-s),)


class Power(NamedTuple):
    b:int
    u:int
    r:int
    t:int                  # start of the active tree in prepared
    prepared:Row           # potentially separated first
    ids:tuple[int,...]     # images of the forest in that tree
    s:int                  # final row of the projected forest (< r)
    n:int                  # keep original prefix through this index
    result:Row             # a lower bound, equality not assumed

    def verify(self,p:Row,k:int=1,level:int=1,*,window=None):
        """k=0 checks the base. k>=1 checks the induction with k old forests.

        level is the index for the two local last-control comparisons.
        """
        assert k>=0 and level>=0
        b,u,r,t,z,ids,s,n,q=self
        x=len(z)
        if window is None:
            a=skip(p,len(p))
        else:
            from marked_splice import window as get_window
            a=get_window(p,b,len(p))
            assert window==a
        assert a and a.level(p)=='tight' and (a.b,a.u,a.r)==(b,u,r)
        if p!=z:
            sep=fence(p,b,r+1)
            assert sep and sep.result==z
            sep.verify(p,level)
        assert rooted(z,t,x) and 1<=s<r and u<=n<b
        assert z[b-1][r-1:]==z[u-1][r-1:]
        assert not any(b<y<t or (y==b and j>r)
                       for col in z[t-1:] for j,y in enumerate(col,1))
        assert q[:n]==z[:n] and len(q)==n+len(ids)+1
        assert q[-1]==(n+1,)+(0,)*(len(p[0])-1)
        assert q[n][0]==u and all(c[0]>=u for c in q[n:-1])
        assert u in chain(z,ids[-1],s-1)
        validate(q)
        old=expand(q,k-1) if k else q[:n]
        nxt=expand(q,k)
        assert nxt==old+relative(q[n:-1],n+1,len(old)+1)
        mid=plug(z,old,u,r)
        last=len(mid)
        if k:
            assert mid[-1][s-1]==x and control(mid[-1])==s
            duplicate=lower(mid)
            # A larger background may contain an arbitrary interval after u.
            # Two more seams suffice to insert the lowered prefix even then.
            extra=expand(mid,level+2)
            assert connected(extra,t,last+last-x)
            assert repeat(extra,t,last,last+last-x)[:last]==duplicate
        else:
            # The next b is available because n<b.
            extra=expand(z,1)
            assert extra[:last]==mid
            duplicate=repeat(extra,t,last,b+x-u)[:last]
            assert duplicate==mid
        ins=z[:b]+relative(old[u:],u,b)
        if k:
            weak=trim(duplicate,last,s,b)
            assert covers(weak,duplicate,range(1,last+1))
            assert project_test(ins,weak,b,x,s,tuple(range(x+1,last+1)),level)
        else:
            assert covers(ins,duplicate,(*range(1,b),*range(x,last+1)))
        # The untouched original starts at t and may use b up to r.
        src=mid if k else extra
        assert not any(b<y<t or (y==b and j>r)
                       for col in src[t-1:] for j,y in enumerate(col,1))
        final=ins+relative(src[t-1:],t,len(ins)+1)
        validate(final)
        off=len(ins)+1-t
        end=ids[-1]+off
        weak=trim(final,end,s,u)
        assert covers(weak,final,range(1,end+1))
        image=(*range(b+1,len(ins)+1),*(v+off for v in ids))
        assert project_test(nxt,weak,u,b,s,image,level)
        return True


def powers(p:Row,a:Skip|None=None):
    """Enumerate a small selection of lower certificates. p is terminal."""
    if a is None:
        validate(p)
        if not p or not standard(p[:-1]):
            raise ValueError('expected a standard proper prefix')
        a=skip(p,len(p))
    if not a or len(p)!=a.x or a.level(p)!='tight' or a.t>=a.x:
        return
    x,b,r,u,_,_,t,_,prot,_=a
    z=p
    if prot:
        f=fence(z,b,r+1)
        if not f:
            return
        z=f.result
        t=b+1
    if not rooted(z,t,len(z)) or not sealed(z,b,t-1,r):
        return
    im={i:i for i in range(1,u)}
    im[b]=u
    word=[]
    h=len(p[0])
    first=lower(z)
    for end in range(t,len(z)+1):
        c=tuple(next((im[v] for v in chain(z,end,j) if v in im),0)
                for j in range(h))
        for s in range(min(r-1,control(z[end-1])),0,-1):
            if u not in chain(z,end,s-1):
                continue
            y=c[:s-1]+(u,)+(0,)*(h-s)
            w=tuple(word)+(y,)
            if w[0][0]!=u or any(v[0]<u for v in w):
                continue
            target=p[:u]+w
            try:
                validate(target)
            except ValueError:
                continue
            ids=tuple(range(t,end+1))
            weak=trim(first,end,s,u)
            if not project_test(target,weak,u,b,s,ids):
                continue
            for n in range(u,b):
                q=p[:n]+relative(w,u+1,n+1)+((n+1,)+(0,)*(h-1),)
                yield Power(b,u,r,t,z,ids,s,n,q)
        word.append(c)
        im[end]=u+len(word)


class PowerStep(NamedTuple):
    lower:Power
    match:Match

    @property
    def kind(self):
        return 'power'

    @property
    def result(self):
        return self.lower.result


def power_step(p:Row,a:Skip|None=None,*,steps=48,width=128,check:int|None=None):
    """Pair a lower certificate with the uniform recurrence upper test."""
    for op in powers(p,a):
        q=op.result
        if q<=p:
            continue
        test=upper(p,q,op.u,op.r,steps=steps,width=width,check=check)
        if test:
            if check is not None:
                for j in range(check+1):
                    op.verify(p,j,check)
            return PowerStep(op,test)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('columns',nargs='+')
    parser.add_argument('--check',type=int,default=2)
    args=parser.parse_args()
    p=parse(' '.join(args.columns))
    op=power_step(p,check=args.check)
    if op:
        print('equirank',matrix_text(op.result))
        print('standard',standard(op.result),'upper',op.match.tag)
    else:
        print('no power certificate')
