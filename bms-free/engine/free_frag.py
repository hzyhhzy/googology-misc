"""Split different columns at different row boundaries, then overlay row numbers.

All indices inside this module are one-based, except Python tuple indices.
The finite closure keeps whole variants, so group comparisons on a pivot
are imposed only for pairs that can be on the same fragment.
"""
from __future__ import annotations
from dataclasses import dataclass
from collections import deque
from free_bms import Row,validate,parse,fmt,control,expand

Tag=tuple[int,int]


@dataclass(frozen=True)
class Variant:
    label: int
    origins: tuple[int,...]    # row r contained original tag (origins[r-1],r), or zero
    ends: tuple[int,...]       # last row of each fragment, including the last

    def pivot(self,r):
        return next(b for b in self.ends if b>=r)

    def fragments(self):
        a=0
        for b in self.ends:
            yield b,tuple((i,r) for r,i in enumerate(self.origins[a:b],a+1) if i)
            a=b

    def seam(self,target,r):
        return Variant(target.label,
                       self.origins[:r-1]+target.origins[r-1:],
                       tuple(a for a in self.ends if a<r)+tuple(b for b in target.ends if b>=r))


@dataclass(frozen=True)
class View:
    result: Row
    anchor: tuple[int,...]
    name: tuple[Tag,...]


@dataclass
class Plan:
    source: Row
    initial: tuple[Variant,...]
    allowed: list[set[Variant]] | None
    rows: dict[Tag,int]
    order: set[tuple[Tag,Tag,int]]

    def view(self,p=None,states=None):
        if p is None:
            p=self.source
            states=self.initial
        assert states is not None and len(states)==len(p)
        height=max(self.rows.values(),default=1)
        need=[0]*(len(p)+1)
        for c in p:
            for r,t in enumerate(c,1):
                if t:
                    b=states[t-1].pivot(r)
                    assert not need[t] or need[t]==b
                    need[t]=b
        anchors=[0]
        out=[]
        names=[(0,0)]
        for v,(c,state) in enumerate(zip(p,states),1):
            assert self.allowed is None or state in self.allowed[state.label]
            target=0
            for b,tags in state.fragments():
                if b==state.ends[0] or tags or b==need[v]:
                    d=[0]*height
                    for e in tags:
                        i,r=e
                        t=c[r-1]
                        assert t and states[t-1].label==self.source[i-1][r-1]
                        s=self.rows[e]
                        assert not d[s-1] and anchors[t]
                        d[s-1]=anchors[t]
                    if b==need[v]:
                        target=len(out)+1
                    out.append(tuple(d))
                    names.append((v,b))
            anchors.append(target)
        return View(tuple(out),tuple(anchors),tuple(names))

    def result(self):
        return self.view().result

    def step(self,p,states,k):
        q=expand(p,k)
        if not (r:=control(p[-1])):
            return q,states[:-1]
        u=p[-1][r-1]
        block=(states[-1].seam(states[u-1],r),)+states[u:-1]
        return q,states[:-1]+block*k


def required(p,loc=None):
    """Mandatory fusions, closed backwards along every edge above the boundary."""
    h=len(p[0]) if p else 0
    # A tag can move to a later copy of an older label. In particular a
    # cut can retain an older high tag while resetting the boundary below it.
    # Use all possible outgoing targets of every label, not just the original.
    from free_rows import schedule as possible_rows
    if loc is None:
        loc=possible_rows(p).possible
    for s in range(1,h):
        low={t for c in p for t in c[:s] if t}
        high={t for c in p for t in c[s:] if t}
        fused=low&high
        changed=True
        while changed:
            old=len(fused)
            fused.update(j for j,tags in enumerate(loc) if j not in fused
                         and any(r>s and p[i-1][r-1] in fused for i,r in tags))
            changed=len(fused)>old
        yield s,fused


def schedule(p: Row, *, fuse=(), exact=False) -> Plan:
    """Extra fusions are pairs (column, boundary). They only change the initial word."""
    h=validate(p)
    from free_rows import schedule as possible_rows
    loc=possible_rows(p).possible
    mandatory=list(required(p,loc))
    extra=set(fuse)
    orig=tuple(Variant(i,tuple(i if t else 0 for t in c),
                      tuple(s for s,group in mandatory if i not in group and (i,s) not in extra)+(h,))
               for i,c in enumerate(p,1))
    allowed=([set() for _ in range(len(p)+1)] if exact else None)
    pending=[set() for _ in loc]
    todo=deque(orig if exact else ())
    weight={(i,r):1 for i,c in enumerate(p,1) for r,t in enumerate(c,1) if t}
    order=set()
    if not exact:
        # Each flag propagates in the other direction as well: if a
        # controller carries a fused gap into a seam, the older label
        # can now have such a gap. Missing gaps prove separation.
        possible=[set() for _ in loc]
        for v in orig:
            possible[v.label].update(s for s in range(1,h) if s not in v.ends)
            for _,tags in v.fragments():
                order.update((x,y,1) for x,y in zip(tags,tags[1:]))
        changed=True
        while changed:
            changed=False
            for v,tags in enumerate(loc):
                for i,r in tags:
                    u=p[i-1][r-1]
                    size=len(possible[u])
                    if u!=v:
                        possible[u].update(s for s in possible[v] if s<r)
                    changed |= size!=len(possible[u])
        for e in weight:
            i,r=e
            u=p[i-1][r-1]
            for z in loc[u]:
                if all(s in possible[u] for s in range(min(z[1],r),max(z[1],r))):
                    order.add((z,e,1) if z[1]<r else (e,z,0))
    def splice(v,w,r):
        e=(v.origins[r-1],r)
        b=w.pivot(r)
        for a,tags in w.fragments():
            if a==b:
                for z in tags:
                    order.add((z,e,1) if z[1]<r else (e,z,0))
                break
        x=v.seam(w,r)
        if x not in allowed[w.label]:
            todo.append(x)
    while todo:
        v=todo.popleft()
        if v in allowed[v.label]:
            continue
        allowed[v.label].add(v)
        for _,tags in v.fragments():
            order.update((x,y,1) for x,y in zip(tags,tags[1:]))
        for w,r in pending[v.label]:
            splice(w,v,r)
        if (r:=control(v.origins)):
            u=p[v.origins[r-1]-1][r-1]
            pending[u].add((v,r))
            for w in allowed[u]:
                splice(v,w,r)
    changed=True
    while changed:
        changed=False
        for x,y,d in order:
            if weight[y]<weight[x]+d:
                weight[y]=weight[x]+d
                assert weight[y]<=y[1]
                changed=True
    return Plan(p,orig,allowed,weight,order)


def compress(p: Row) -> Row:
    return schedule(p).result()


if __name__=='__main__':
    from sys import argv
    z=schedule(parse(' '.join(argv[1:])))
    print(fmt(z.result()))
    print('inequalities',len(z.order))
