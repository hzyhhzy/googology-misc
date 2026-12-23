"""Peel inactive high targets when no later column re-enters the interval.

At each successful step the largest target of a visibility violation
strictly decreases, independently of the size of the copied blocks.
See free-peel.zh-CN.md.
"""
from __future__ import annotations

from functools import lru_cache

from free_bms import Row,fmt,parse,validate
from free_box import Box
from free_visible import reach,sees,solve as visible


def failures(p: Row):
    """All (target, source) pairs outside the interval condition."""
    return [(t,i) for i,(f,t) in enumerate(p,1) if t and not sees(p,t,i)]


def steps(p: Row):
    """Yield the original and successive tables with their next obstruction."""
    while True:
        bad=failures(p)
        if not bad:
            yield p,0,0
            return
        a=max(bad)[0]
        b=reach(p,a,len(p)+1)
        yield p,a,b
        if any(t==a and i<=b for t,i in bad):
            return
        p=Box(p,a,b).result()


def reduce(p: Row):
    """A finite equivalent table; tell the caller if the scan applies."""
    for q,a,b in steps(p):
        pass
    return q,not a


@lru_cache(1024)
def quick(p: Row):
    """Peel before symbolic evaluation when all intermediates stay small."""
    limit=len(p)**2
    for q,a,b in steps(p):
        if not a:
            return visible(q)
        copies=sum(c[-1]==a for c in q[b:])
        if len(q)+1+(b-a+1)*copies>limit:
            return


def candidate(p: Row):
    """One-step sufficient condition that uses just the original table."""
    # All failures point to one interval. Internal high parents stay internal.
    bad=failures(p)
    if not bad:
        return True
    a=bad[0][0]
    b=reach(p,a,len(p)+1)
    return (all(t==a and i>b for t,i in bad) and
            not any(0<t<a for f,t in p[a-1:b]))


@lru_cache(4096)
def solve(p: Row):
    if not p:
        return ()
    if len(p[0])!=2:
        return
    q,ok=reduce(p)
    if ok:
        return visible(q)


if __name__=='__main__':
    from sys import argv
    p=parse(' '.join(argv[1:]))
    if validate(p)!=2:
        raise SystemExit("two rows required")
    for q,a,b in steps(p):
        print(fmt(q),f'[{a},{b}]' if a else 'visible')
    print('OUTSIDE' if a else fmt(visible(q)))
