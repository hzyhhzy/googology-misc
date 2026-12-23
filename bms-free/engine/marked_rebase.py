"""Compare at an earlier parent, then move whole descent certificates back.

Absolute addresses, starting at 1. The fixed prefix E is left untouched.
The old parent is suppressed only in the added part. Only the new parent
and positions strictly before the old parent can occur as external parents
there. See marked-rebase.zh-CN.md.
"""
from __future__ import annotations

from parents import Row, chain, control, covers, expand, lower, matrix_text, parse, relative, standard, validate
from marked_block import sealed
from marked_context import Rewrite
from marked_high import Skip, skip
from marked_independent import Arm, Contraction, bounded, compact, regular
from marked_linked import Decision, Part, constant, final_piece, reanchor, stored
from marked_return import exact, first_child
from ordinary_critical import Critical
from ordinary_general import locate


def move(p:Row,n:int,old:int,new:int):
    """Change one external address beyond a fixed prefix of n-1 columns."""
    return p[:n-1]+reanchor(p[n-1:],old,new)


def eligible(p:Row,a:Skip):
    """All the intermediate seams agree at a strict ancestor of u."""
    x,b,r,u=a[:4]
    if a.level(p)!='seam' or p[x-1][0]==b or not sealed(p,b,x,r):return
    if not standard(stored(p[:x],b)):return
    tail=p[b-1][r-1:]
    t=next((j for j in chain(p,u,r-1) if p[j-1][r-1:]==tail),None)
    if not t:return
    seq=tuple(reversed([j for j in chain(p,x,r-2) if j>=u and p[j-1][r-1]<u]))
    if not seq or seq[0]!=u or seq[-1]!=b:return
    if any(p[j-1][r-1:]!=tail for j in seq[1:]):return
    return t,seq


def contraction(z:Row,op:Contraction,n:int,u:int,r:int,t:int,k:int):
    """Check the contraction itself at the real address, even for marked z."""
    g,a,s,d,q=op
    x=len(z)
    w=len(g)-a
    v=a+d*w
    h=x-v
    assert n<=a<v<=x and g[-1][s-1]==a and control(g[-1])==s
    assert q>g>z and exact(g,q,check=True)
    assert z[:x-1]==expand(g,d+1,limit=x-1)
    assert covers(q,z,(*range(1,a),*range(v,x+1)))
    if s==1:
        assert z==z[:v-1]+relative(q[a-1:],a,v)
        assert exact(z[:len(g)-1],q,check=True)
    elif not h:
        assert s<r
        from ordinary_general_check import pad_head
        from ordinary_general import Move
        middle=z[-1][:r-1]+constant(t,1,len(z[0])-r+1)
        rule=Move(x,middle,g,a,s,x,a+1,0,False,False,None,q,q)
        pad_head(z,rule,k)
    else:
        assert Critical(g,s,a,w,d,h,'body',q)._body(z,k)
    return True


def compare_part(p:Row,i:int,j:int,t:int,*,check:int|None=None):
    x=len(p)
    r=control(p[-1])
    u=p[-1][r-1]
    local=final_piece(p,i,j,check=check)
    z=local.result
    if any(t<=b<u or b==u and k>r for c in z[x-1:] for k,b in enumerate(c,1)):return
    f=move(z,x,u,t)
    try:
        validate(f)
    except ValueError:
        return
    if local.power:
        if not regular(f,x,t,r):return
        return local
    if not bounded(f,x,t,r) or not regular(lower(f),x,t,r):return
    ac=compact(f,x,t,check=check)
    steps=[]
    cur=z
    for st in ac.steps:
        g=move(st.gate,x,t,u)
        q=move(st.result,x,t,u)
        node=Contraction(g,st.a,st.s,st.d,q)
        assert exact(g,q)
        if check is not None:
            assert contraction(cur,node,x,u,r,t,check)
        steps.append(node)
        cur=q
    assert cur==move(ac.result,x,t,u)
    return local._replace(global_arm=Arm(z,tuple(steps),cur),result=cur)


def decide(p:Row,a:Skip,t:int,seq:tuple[int,...],*,check:int|None=None):
    x,b,r,u=a[:4]
    assert len(p)==x
    parts=[]
    for i,j in zip(seq,seq[1:]+(x,)):
        val=compare_part(p,i,j,t,check=check)
        if val is None:return
        parts.append(val)
    unit=p[:-1]+(constant(u,r,len(p[0])),)
    left=max(unit,*(s.result for s in parts[:-1]))
    h=max(left,parts[-1].result)
    best=next((j for j,s in enumerate(parts) if s.result==h),-1)
    d=Decision(tuple(parts),best,h)
    assert all(exact(s,h) for s in (unit,*(z.result for z in parts)))
    assert all(exact(s,left) for s in (unit,*(z.result for z in parts[:-1])))
    if check is not None:
        from marked_linked_check import check as verify
        assert verify(p,d,check,turn=1,all_lower=True)
        assert verify(p,d,0,turn=0,all_lower=True)
    return left,d


def replace(p:Row,x:int|None=None,*,check:int|None=None):
    if check is not None:validate(p)
    if x is None:
        hit=locate(p)
        if not hit:return
        x=hit[0]
    if not 2<=x<=len(p) or not standard(p[:x-1]):return
    a=skip(p,x)
    if not a:return
    bundle=eligible(p,a)
    if not bundle:return
    t,seq=bundle
    result=decide(p[:x],a,t,seq,check=check)
    if not result:return
    left,d=result
    b,r,u=a.b,a.r,a.u
    v=first_child(p,b,u)
    q=p[:b-1]+(a.high,)
    if d.result>left:
        q+=relative(d.parts[-1].representative()[x-1:],x,b+1)
    out=q+relative(p[x:],x+1,len(q)+1)
    assert p<out and len(out)<=len(p)+int(d.parts[-1].protected)
    op=Rewrite(a,v,d,left,q,out)
    if check is not None:assert op.verify(p,check)
    return op


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    opt=cli.parse_args()
    try:
        p=parse(' '.join(opt.columns))
        validate(p)
        op=replace(p,check=opt.check)
    except ValueError as err:
        cli.error(str(err))
    if not op:
        print('not applicable')
        raise SystemExit(1)
    print('x b r u',*op.info[:4],'t',eligible(p,op.info)[0],op.kind)
    print(matrix_text(op.result))
