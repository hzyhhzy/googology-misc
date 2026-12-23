"""A highest cut and one lower cut to the immediate predecessor, with no later use."""
from __future__ import annotations
from free_bms import Row,control,expand,parse,fmt,validate
from free_cap import chain
from parents import diagonal


def possible(p: Row):
    if not p or len(p[0])<3:
        return frozenset()
    h=len(p[0])
    used={a for c in p for a in c if a}
    return frozenset(i for i,c in enumerate(p,1)
                     if i>=2 and i not in used and c[-1]==i-1
                     and not p[i-2][-1] and c[:-1].count(i-1)==1
                     and c[0]<i-1 and c[control(c[:-1])-1]==i-1)


def replace(p: Row,slots=None) -> Row:
    """Substitute simultaneously. A replaced column is never directly referenced."""
    if slots is None:
        slots=possible(p)
    if not slots:
        return p
    h=len(p[0])
    index=[0]
    out=[]
    for i,c in enumerate(p,1):
        v=len(out)+1
        index.append(v)
        z=tuple(index[t] for t in c)
        if i in slots:
            assert z[-1]==v-1 and not out[-1][-1]
            out.extend((z[:-1]+(0,), (v,)+(0,)*(h-1), (v+1,v+1)+(0,)*(h-2)))
        else:
            out.append(z)
    return tuple(out)


def lower(p: Row):
    """Remove a full highest row, reducing the height for the recursive call."""
    if not p or len(p[0])<3:
        return
    sites={i for i,c in enumerate(p,1) if c[-1]}
    if sites and sites<=possible(p):
        return tuple(c[:-1] for c in replace(p,sites))


def cap(p: Row):
    if not p or len(p[0])<3 or not (m:=control(p[-1])):
        return
    # Reaching the full height requires the original controller in the top row.
    if m!=len(p[0]) or len(chain(p))!=m-1:
        return
    a=expand(p,2)
    if lower(a):
        return diagonal(m,2)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    validate(p)
    q=cap(p)
    if q:
        print('rank',fmt(q))
    else:
        print('rewrite',fmt(replace(p)))
