"""Research driver for arbitrary marked parents. Absolute addresses, 1-based.

Positive labels are the remaining columns of the initial preparation.
An unlabelled interval after such a column is its private prefix of children.
Negative labels denote isolated power controls, named by their first parent.
The output is checked for standardness. The invariant proof is in progress.
No partial state is reported as a normal form.
"""
from __future__ import annotations

from collections import Counter
from typing import NamedTuple

from parents import (Row, chain, control, lower, matrix_text, parse, relative,
                     standard, validate, seek)
from ordinary_general import external, locate, project_gate, step
from ordinary_total import fixed_step, normalize as ordinary_normalize
from marked_prefix import ordinary, attach_front
from marked_spans import prepare
from marked_gap import crossing
from marked_high import skip, raise_skip
from marked_context import replace as context
from marked_follow import replace as follow
from marked_rebase import replace as rebase
from marked_witness import project
from marked_return import exact, first_child

Labels=tuple[int,...]


def ends(labels:Labels):
    """For an original column i, the last position of its private interval."""
    f=list(range(len(labels)))
    for i in range(len(labels)-2,0,-1):
        if not labels[i+1]:
            f[i]=f[i+1]
    return f


def render(p:Row,t:Labels):
    return ''.join(('' if j>0 else '*' if j==0 else '~')+matrix_text((c,))
                   for c,j in zip(p,t[1:]))


class Edit(NamedTuple):
    kind:str
    x:int
    anchor:int
    result:Row
    labels:Labels
    positions:Labels # origin of each new position, including dummy index 0


class Result(NamedTuple):
    answer:Row
    steps:int
    initial:int
    widest:int
    counts:dict[str,int]


def change(p:Row,t:Labels,*,check:int|None=None,jump=False):
    """Choose one move on an already prepared state. A missing case raises."""
    hit=locate(p)
    if not hit:return
    x=hit[0]
    f=ends(t)
    owner=next(i for i in range(x,0,-1) if t[i])
    positions=tuple(range(len(t)))
    def emit(kind,a,q,keep,extra,after,new_tags=None):
        """Keep 1..keep, insert positions in extra, then retain after..end."""
        extra=tuple(extra)
        src=positions[:keep+1]+extra+positions[after:]
        if new_tags is None:new_tags=tuple(t[j] for j in extra)
        tags=t[:keep+1]+new_tags+t[after:]
        assert q>p and len(tags)==len(src)==len(q)+1
        if kind.endswith('sibling-low'):
            # Late first-row references to a now use the surviving sibling.
            tags=(0,)+tuple(-tags[c[0]] if label<0 else label
                            for c,label in zip(q,tags[1:]))
        if check is not None:validate(q)
        return Edit(kind,x,a,q,tags,src)

    def on_gate(op,source=None):
        a,s,v=op.a,op.s,op.v
        name='project-' if source is not None else ''
        inside=owner<x and a>=owner
        if inside:
            assert x==f[owner]
            if source is not None:
                # The final positive suffix strictly before owner may be
                # marked. The entire projection keeps this suffix verbatim.
                assert seek(p[:x-1],p[x-1],op.critical)
                op=project_gate(p[:x],(x,op.critical,op.gate))
                assert not op.active and not op.separation and not op.cap
                name='external-'
                source=None
        if s==1 and t[a]<=0 and any(a<=y<v for c in p[x:] for y in c):
            # Discard only the unreferenced initial copies. The first
            # referenced sibling stays in place with *all* its incoming edges.
            z=next(i for i in range(a,v) if t[i]>0)
            assert z>a and not any(a<=y<z for c in p[z-1:] for y in c)
            return emit('trim',a,p[:a-1]+relative(p[z-1:],z,a),a-1,(),z)
        if source is not None:
            proj=project(p,source,fixed=True,check=check)
            assert proj is not None
            front=proj.front
            op=proj.op
        else:
            front=attach_front(p,op)
        assert 'fence' not in front.kind
        if front.kind in ('sibling','sibling-low'):
            assert s==1
            return emit(name+front.kind,a,front.result,a-1,(),v)
        if s==1:
            assert front.kind=='sibling-active' and t[a]>0
            # Stop at the first lift that preserves external parents.
            src=source if source is not None else p[:x]
            end=external(src,x,op.critical,a)
            if check is not None:
                assert end==p[x-1] or seek(p[:x-1],p[x-1],end)
            q=p[:a-1]+relative(p[v-1:x-1]+(end,),v,a)
            if check is not None:assert exact(p[:front.t-1],q,check=True)
            front=front._replace(q=q,result=q+relative(
                p[front.t-1:],front.t,len(q)+1))
        assert t[a]>=0
        assert front.t>f[a] and (t[a] or front.t>x)
        k=len(front.q)-a
        return emit(name+front.kind,a,front.result,a,(a,)*k,front.t,(0,)*k)

    if ordinary(p[:x]):
        op,ref=fixed_step(p[:x],jump=jump)
        assert op and not op.separation
        if check is not None:
            assert op.check(p[:x],check,fixed=ref)
        return on_gate(op)

    gp=crossing(p,x)
    if gp:
        if check is not None:gp.verify(p,check)
        j,b=gp.j,gp.b
        if gp.kind=='delete':
            return emit('gap-delete',j,gp.result,j-1,(),x)
        assert gp.kind!='shield' and t[b]>0
        return emit('gap-'+gp.kind,b,gp.result,j-1,(b,),gp.t)

    a=skip(p,x)
    assert a
    _,b,r,u=a[:4]
    assert t[b]>0 and t[u]>0 and b<owner
    def raise_to(kind,col):
        assert not a.protected and a.t>f[b]
        assert col>p[b-1]
        q=p[:b-1]+(col,)+relative(p[a.t-1:],a.t,b+1)
        if check is not None:
            top=raise_skip(p,a,check=check)
            if col!=top.result[b-1]:
                assert top.result[b-1]==a.seam and exact(q[:b],top.result[:b],check=True)
                assert exact(p[:a.t-1],q[:b],check=True)
                assert not p[b-1][r-1] or p[b-1][r-1] in chain(q,b,r-1)
            else:assert q==top.result
        return emit(kind,b,q,b,(),a.t)

    mode=a.level(p)
    if mode=='high':return raise_to('high',a.high)
    if p[x-1][0]==b:
        q=p[:b-1]+(a.high,)+relative(p[x:],x+1,b+1)
        return emit('direct',b,q,b,(),x+1)
    if mode=='seam':
        j=u
        while p[j-1][r-1]==p[j-1][0]>0:
            j=p[j-1][0]
        middle=p[b-1][:r-1]+p[j-1][r-1:]
        if middle>p[b-1]:
            return raise_to('seam' if u==j else 'intermediate',middle)
        assert middle==p[b-1] and j<u

    y=p[:x-1]+(p[x-1][:r-1]+p[b-1][r-1:],)
    assert ordinary(y)
    if not standard(y):return on_gate(step(y),y)

    v=first_child(p,b,u)
    if mode=='tight':
        op=context(p,x,check=check)
        name='critical'
    elif r<len(p[0]) and p[v-1][r]==u:
        op=follow(p,x,check=check)
        name='later'
    else:
        op=rebase(p,x,check=check)
        name='earlier'
    assert op is not None,(name,x,b,r,u,render(p,t))
    part=op.last
    assert not part.protected
    k=len(op.front)-b
    start=part.d
    extra=()
    if k:
        assert t[start]>0 and start+k-1<=x
        if part.power:
            extra=t[start:start+k-1]+(-t[start],)
        else:extra=t[start:start+k]
    return emit(name+'-'+op.kind,b,op.result,b,range(start,start+k),x+1,extra)


def solve(p:Row,*,check:int|None=None,limit:int|None=None,jump=False,
          finish=True,trace=False,stop_ordinary=True):
    """The optional limit concerns core moves only. Its exhaustion raises."""
    validate(p)
    if check is not None and check<0 or limit is not None and limit<0:
        raise ValueError('nonnegative index and budget required')
    if finish and ordinary(p) and stop_ordinary:
        q=ordinary_normalize(p,check=check is not None,k=check or 0)
        return Result(q,0,len(p),max(len(p),len(q)),{})
    q=prepare(p,first=2,verify=check is not None,k=check or 0)
    n=peak=len(q)
    slots=t=tuple(range(n+1))
    count=Counter()
    num=0
    if trace:print('prepared',render(q,t),flush=True)
    while True:
        if check is not None:
            from marked_core_check import verify_state, verify_slots
            verify_state(q,t,n)
            verify_slots(t,slots,n)
        if stop_ordinary and ordinary(q):
            if finish:q=ordinary_normalize(q,check=check is not None,k=check or 0)
            break
        move=change(q,t,check=check,jump=jump)
        if not move:break
        if num==limit:raise RuntimeError(f'core move limit {limit} exceeded')
        if check is not None:slots=tuple(slots[j] for j in move.positions)
        q,t=move.result,move.labels
        num+=1
        peak=max(peak,len(q))
        count[move.kind]+=1
        if trace:
            print(num,move.kind,move.x,move.anchor,render(q,t),flush=True)
    assert standard(q) if finish else ordinary(q)
    return Result(q,num,n,peak,dict(count))


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    cli.add_argument('--check',type=int)
    cli.add_argument('--limit',type=int)
    cli.add_argument('--trace',action='store_true')
    cli.add_argument('--jump',action='store_true')
    cli.add_argument('--stats',action='store_true')
    cli.add_argument('--full',action='store_true',help='continue the core rule even on ordinary input')
    args=cli.parse_args()
    if not __debug__:cli.error('run with assertions enabled')
    try:
        out=solve(parse(' '.join(args.columns)),check=args.check,limit=args.limit,
                  jump=args.jump,trace=args.trace,stop_ordinary=not args.full)
    except (RuntimeError,ValueError) as err:
        cli.error(str(err))
    if args.stats:print('prepared',out.initial,'peak',out.widest,'steps',out.steps,out.counts)
    print(matrix_text(out.answer))
