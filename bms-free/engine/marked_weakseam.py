"""Return ending at u when the natural seam would reintroduce t=p_r(u).

When t is absent, comparisons with t at and above row r as ancestor
are unnecessary. See marked-weakseam.zh-CN.md. All addresses start at 1.
"""
from __future__ import annotations

from parents import (Row, chain, compressed_path, control, covers, expand, matrix_text,
                     parse, relative, standard, validate)
from ordinary_critical import Critical
from ordinary_general import merge
from ordinary_order import ends, relative as subtree
from marked_high import Skip, skip
from marked_independent import Arm, Contraction, bounded
from marked_linked import choose_by_cuts
from marked_prefix import ordinary
from marked_return import exact


def reduced(p:Row,u:int,r:int):
    """The second seam. The first one has r-parent t, this one p_r(t)."""
    t=p[u-1][r-1]
    assert t and p[u-1][r:]==p[t-1][r:]
    return p[:-1]+(p[-1][:r-1]+p[t-1][r-1:],)


def regular2(p:Row,n:int,u:int,r:int):
    """Forbid direct incoming edges to u or t in rows > r."""
    t=p[u-1][r-1]
    if not t or not bounded(p,n,u,r) or not standard(p[:n-1]):
        return False
    if any(t in c[r:] for c in p[u:]):return False
    last=ends(p)
    known={}
    def word(i):
        if i not in known:known[i]=subtree(p,i,last[i])
        return known[i]
    for b,y in enumerate(p[n-1:],n):
        for k,addr in enumerate(y):
            for i in (range(1,b) if not k else chain(p,b,k-1)):
                if p[i-1][k]!=addr:continue
                if i<n and (not k or i>u or (i in (u,t) and k>=r)):continue
                left,right=p[i-1][k+1:],y[k+1:]
                if left<right or left==right and word(i)<word(b):return False
    return True


def initial(p:Row,n:int,u:int,r:int):
    """First possible lift on the chain to u with the weaker high suffix."""
    t=p[u-1][r-1]
    h=len(p[0])
    for i,c in enumerate(p[n-1:],n):
        if c[r-1:]==p[t-1][r-1:] and u in chain(p,i,r-2):
            return p[:i-1]+(c[:r-1]+(u,)+(0,)*(h-r),)
    raise ValueError('missing weak seam')


def locate_from(p:Row,source:Row,n:int):
    """Maximal agreement with the desired last column, starting at source."""
    state=source
    gate=None
    m=len(p)
    for i in range(n-1,m):
        y=state[i]
        if y==p[i]:continue
        upper,critical=merge(p,y,p[i])
        if upper:gate=p[:i]+(upper,)
        if critical:
            assert i+1==m and gate
            return critical,gate
        w=i+1-upper[control(upper)-1]
        state=expand(gate,(m-i+w-1)//w,limit=m)
    return None


def test_contraction(p:Row,op:Contraction,n:int,u:int,r:int,k:int):
    g,a,s,d,q=op
    x=len(p)
    w=len(g)-a
    v=a+d*w
    phase=x-v
    assert n<=a<v<=x and g[-1][s-1]==a and control(g[-1])==s
    assert regular2(g,n,u,r) and exact(g,q,check=True)
    assert covers(q,p,(*range(1,a),*range(v,x+1)))
    assert p[:x-1]==expand(g,d+1,limit=x-1)
    if s==1:
        assert p==p[:v-1]+relative(q[a-1:],a,v)
        assert exact(p[:len(g)-1],q,check=True)
    elif not phase:
        assert s<r
        assert Critical(g,s,a,w,d,0,'head',q)._head(p,k)
    else:
        assert Critical(g,s,a,w,d,phase,'body',q)._body(p,k)
    return True


def compact2(p:Row,n:int,u:int,*,check:int|None=None):
    """Close contractions after E when the lower representative is reduced()."""
    r=control(p[-1])
    t=p[u-1][r-1]
    base=reduced(p,u,r)
    top=initial(base,n,u,r)
    if check is not None:
        validate(p)
        assert r>=2 and p[-1][r-1]==u
        assert bounded(p,n,u,r) and all(t not in c for c in p[n-1:])
        assert regular2(base,n,u,r) and regular2(top,n,u,r)
        assert exact(base,top,check=True)
    path=compressed_path(base,top)
    assert path
    final=len(path)-1
    z=p
    steps=[]
    while True:
        x=len(z)
        while final>=0 and path[final].width>x:
            final-=1
        assert final>=0
        node=path[final]
        g=z[:node.width-1]+(node.final,)
        mid=z[-1][:r-1]+(t,)+(0,)*(len(z[-1])-r)
        if len(g)==x and g[-1]==mid:
            if check is not None:
                assert regular2(z,n,u,r) and exact(z,top,check=True)
                assert locate_from(z,top,n) is None
            return Arm(p,tuple(steps),z)
        if check is not None:
            assert locate_from(z,top,n)==(mid,g)
        s=control(g[-1])
        a=g[-1][s-1]
        w=len(g)-a
        d,l=divmod(x-a,w)
        v=a+d*w
        assert a>=n and d>0 and (l or s<r)
        if s==1:
            q=z[:a-1]+relative(z[v-1:],v,a)
        elif l:
            q=z[:a+l-1]+relative(z[-1:],v,a)
        else:
            q=z[:a-1]+(z[a-1][:r-1]+z[-1][r-1:],)
        assert q>g>z and len(q)<x and q[-1][r-1]==u
        op=Contraction(g,a,s,d,q)
        if check is not None:
            assert test_contraction(z,op,n,u,r,check)
            assert ordinary(q) and reduced(q,u,r)==base[:len(q)]
        steps.append(op)
        z=q

def qualifying(p:Row,a:Skip):
    """Return the cuts, or None if the theorem does not apply."""
    x,b,r,u=a[:4]
    if a.level(p)!='seam':return
    t=p[u-1][r-1]
    if not t or p[u-1][0]!=t or p[u-1][r:]!=p[t-1][r:]:return
    if p[b-1][r-1:]!=p[t-1][r-1:]:return
    if any(t in c for c in p[u:x]):return
    if not standard(reduced(p[:x],u,r)):return
    cuts=tuple(reversed([v for v in chain(p,x,r-2)
                         if v>=u and p[v-1][r-1]<u]))
    assert cuts[0]==u and cuts[-1]==b
    assert all(p[v-1][r-1:]==p[t-1][r-1:] for v in cuts[1:])
    return cuts


def choose(p:Row,*,check:int|None=None):
    """Choose on the prefix alone. For a later context use replace()."""
    validate(p)
    if not p or not standard(p[:-1]):return
    a=skip(p,len(p))
    if not a:return
    cuts=qualifying(p,a)
    if cuts:return choose_by_cuts(p,cuts,check=check,weak=True)


def replace(p:Row,x:int|None=None,*,check:int|None=None):
    """Use the new comparison, leaving all admissible later edges attached."""
    from marked_context import replace as context
    if x is None:
        from ordinary_general import locate
        hit=locate(p)
        if not hit:return
        x=hit[0]
    if not 2<=x<=len(p) or not standard(p[:x-1]):return
    a=skip(p,x)
    if a and qualifying(p,a):
        return context(p,x,check=check)


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    cli.add_argument('--trace',action='store_true')
    opt=cli.parse_args()
    try:
        data=parse(' '.join(opt.columns))
        validate(data)
        move=replace(data,check=opt.check)
    except ValueError as err:
        cli.error(str(err))
    if move is None:
        print('not applicable')
        raise SystemExit(1)
    if opt.trace:
        a=move.info
        print('x b u t r',a.x,a.b,a.u,data[a.u-1][a.r-1],a.r,move.kind)
        if move.decision:
            for i,v in enumerate(move.decision.parts):
                arm=v.global_arm
                print('part',v.i,v.j,'compact',len(arm.steps) if arm else 'forest',
                      matrix_text(v.result[a.x-1:]),'*' if move.decision.best==i else '')
    print(matrix_text(move.result))
