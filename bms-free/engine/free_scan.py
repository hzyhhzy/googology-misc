"""Right-to-left elimination when every exposed control has an external low part.

No ancestry test. Multiple nonzero entries in a column, arbitrary height,
and crossed edges are permitted. Failure is an explicit witness, never
interpreted as a negative answer about standardizability.
"""
from __future__ import annotations
from collections import deque
from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from arithmetic import exp_omega
from free_bms import *
from free_words import Word, atom, join, ideal, selected, length, EMPTY
from parents import diagonal


@dataclass
class Obstruction:
    column: int
    token: Column


def closure(start, ops):
    """Forward orbit of a finite family of prefix replacements."""
    seen=dict.fromkeys(start)
    todo=deque(seen)
    while todo:
        state=todo.popleft()
        for prefix in ops:
            new=prefix+state[len(prefix):]
            if new not in seen:
                seen[new]=None
                todo.append(new)
    return tuple(seen)


def run(w: Word, initial: dict, act: Callable[[tuple],tuple | None], h=1,
        *, increments=False):
    """Y_z <- Y_z (Y_{f(z)})^omega, f replacing the prefix by act(letter).

    None is an ordinary letter. The empty tuple is a real identity action.
    All generators of a limit word use multiplicatively indecomposable caps.
    """
    y=initial
    inc=dict.fromkeys(y,EMPTY)
    labels={t:act(t) for t in w.letters}
    omega=exp_omega(diagonal(h,1))

    @lru_cache(None)
    def plain(x):
        if all(labels[t] is None for t in x.letters):
            return x
        if x.kind=='atom':
            return EMPTY
        if x.kind=='join':
            return join(plain(x.data[0]),plain(x.data[1]))
        return ideal((plain(v),k) for v,k in x.data)

    pending=[w]
    while pending:
        v=pending.pop()
        if v is EMPTY:
            continue
        ops={labels[t] for t in v.letters if labels[t] is not None}
        if not ops:
            delta=dict.fromkeys(y,v)
        elif v.kind=='join':
            pending.extend(reversed(v.data))
            continue
        elif v.kind=='atom':
            a=labels[v.data[0]]
            delta={z:ideal(((y[a+z[len(a):]],omega),)) for z in y}
        else:
            assert v.kind=='ideal'
            levels=[]
            for j in sorted({len(a) for a in ops}):
                cap=exp_omega(selected(v,lambda t:labels[t] is not None and len(labels[t])<=j,h))
                exact=tuple(a for a in ops if len(a)==j)
                smaller=tuple(a for a in ops if len(a)<=j)
                levels.append((j,cap,exact,smaller))
            large=levels[-1][1]
            both=[(plain(u),max(k,large)) for u,k in v.data]
            delta={}
            for z in y:
                pairs=both.copy()
                for j,cap,exact,smaller in levels:
                    states=closure((a+z[j:] for a in exact),smaller)
                    pairs.extend((y[state],cap) for state in states)
                delta[z]=ideal(pairs)
        if increments:
            inc={z:join(inc[z],delta[z]) for z in y}
        new={}
        for z in y:
            part=delta[z]
            # When this register is a generator of the limit ideal, that
            # ideal already contains the initial register and an entire tail.
            if part.kind=='ideal' and any(vv is y[z] for vv,_ in part.data):
                new[z]=part
            else:
                new[z]=join(y[z],part)
        y=new
    return (y,inc) if increments else y


def action(i,token):
    if i not in token:
        return None
    m=control(token)
    if token[m-1]!=i or i in token[:m-1]:
        raise ValueError('a low slot is not external')
    return token[:m-1]


def step(i: int, heads: tuple[Column,...], w: Word, *, h=1):
    """Read all variants of the initial column needed at this boundary."""
    variants=closure(heads,tuple(a for t in w.letters if (a:=action(i,t)) is not None))
    return run(w,{z:atom(z) for z in variants},lambda t:action(i,t),h)


def bad(i: int,w: Word):
    for t in w.letters:
        if max(t,default=0)>i or i in t and (t[control(t)-1]!=i or t.count(i)>1):
            return Obstruction(i,t)


def relative(p: Row, start=1, *, h=1, tail: Word=EMPTY):
    """Compute a word on full exterior columns or the first failed check."""
    validate(p)
    if not 1<=start<=len(p)+1:
        raise ValueError("cut out of range")
    w=tail
    for i in range(len(p),start-1,-1):
        if d:=bad(i,w):
            return d
        z=p[i-1]
        w=step(i,(z,),w,h=h)[z]
    return w


def normalize(p: Row) -> Row | None:
    w=relative(p)
    if isinstance(w,Obstruction):
        return
    if not p:
        return ()
    assert w.letters=={(0,)*len(p[0])}
    return tuple((x,)+(0,)*(len(p[0])-1) for (x,) in length(w))


@lru_cache(4096)
def low_origins(p: Row):
    """Keep the physical label of each low zero as a negative external address."""
    w=EMPTY
    for i in range(len(p),0,-1):
        if bad(i,w):return
        c=p[i-1]
        z=c if c[0] else (-i,)+c[1:]
        w=step(i,(z,),w)[z]
    assert all(t[0]<0 and not any(t[1:]) for t in w.letters)
    return w


def projection(p: Row,marks):
    if not p:return ()
    if w:=low_origins(p):
        return tuple((x,)+(0,)*(len(p[0])-1)
                     for (x,) in selected(w,lambda t:-t[0] in marks,1))


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    args=cli.parse_args()
    p=parse(' '.join(args.columns))
    q=normalize(p)
    print(matrix_text(q) if q is not None else relative(p))
