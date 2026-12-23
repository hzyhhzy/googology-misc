"""Two-row skeletons with arbitrary-height standard blocks.

The formal symbols O1, O2, ... name the ordered blocks used in a particular
comparison. Their numerical subscripts are local, never global ordinals.
"""
from __future__ import annotations
from functools import lru_cache
from importlib import import_module
from pathlib import Path
from typing import NamedTuple
import sys

from parents import Row, Column, control, validate, standard, expand, diagonal
from arithmetic import translate, kernel, head


_home = str(Path(__file__).resolve().parent.parent)
if _home not in sys.path:
    sys.path.insert(0, _home)
tower = import_module("bms-two-row.tower")
o = tower.ordinals


def same(t: int, d: int, h: int) -> Column:
    return (t,)*d + (0,)*(h-d)


def base(s: Row) -> Row:
    """Greatest block prefix. Requires nonempty standard input, height >= 3."""
    h = len(s[0])
    a = kernel(head(s))
    g = same(1, 2, h)
    for i, c in enumerate(a):
        if c == g and (i+1 == len(a) or a[i+1][:3] != (i+1,)*3):
            return a[:i]
    return a


def following(block: Row) -> Row:
    """Next block in standard order, including the initial one-column case."""
    h = len(block[0])
    if len(block) == 1:
        return block + (same(1, 3, h),)
    return block + (same(1, 2, h), same(len(block)+1, 3, h))


class Unit(NamedTuple):
    p: int
    q: int
    block: Row = ()


Plan = tuple[Unit, ...]


@lru_cache(16384)
def partition(s: Row) -> Plan | None:
    """Cut at physical positions, then retain the address of each first column."""
    if not s:
        return ()
    n, h = len(s), len(s[0])
    if h < 3:
        return tuple(Unit(c[0],c[1] if h==2 else 0) for c in s)
    last = [0]*(n+1)
    for j,c in enumerate(s,1):
        for t in c:
            if t:
                last[t] = j
    ok = {n:(n,())}
    for i in range(n-1,-1,-1):
        c = s[i]
        if control(c)>2:
            continue
        if i+1 in ok:
            ok[i] = (i+1,())
            continue
        if c[1]:
            continue
        right = 0
        for j in range(i+2,n+1):
            col = s[j-1]
            if not col[0] or any(0<t<=i for t in col):
                break
            right = max(right,last[j])
            if j<right or j not in ok:
                continue
            b = diagonal(h,1) + translate(s[i+1:j],-i)
            if base(b)==b and standard(b):
                ok[i] = (j,b)
                break
    if 0 not in ok:
        return None
    result = []
    pos = {0:0}
    i = 0
    while i < n:
        j, b = ok[i]
        p, q = s[i][:2]
        pos[i+1] = len(result)+1
        result.append(Unit(pos[p],pos[q],b))
        i = j
    return tuple(result)


def alphabet(*plans: Plan) -> tuple[Row,...]:
    return tuple(sorted({x.block for plan in plans for x in plan if x.block}))


def scan(plan: Plan, blocks=None, *, verify=True):
    """Return a code, interpreted relative to this comparison's alphabet."""
    if blocks is None:
        blocks = alphabet(plan)
    idx = {b:i for i,b in enumerate(blocks,1)}
    row, loc, weights = [], [0], {}
    for p, q, b in plan:
        row.append((loc[p],0))
        loc.append(len(row))
        if b:
            assert not q
            row.append((loc[-1],0))
            weights[len(row)] = o.regular(idx[b])
        elif q:
            row.append((loc[-1],loc[q]))
    engine = tower.Scanner(tuple(row),verify=verify,weights=weights,reserve=len(blocks))
    return engine.value()


def materialize(plan: Plan, h: int) -> Row:
    result, loc = [], [0]
    for p,q,b in plan:
        loc.append(len(result)+1)
        result.append((loc[p],loc[q])+(0,)*(h-2))
        if b:
            assert not q
            result.extend(translate(b[1:],loc[-1]-1))
    return tuple(result)


def compare(a: Plan,b: Plan) -> int:
    blocks = alphabet(a,b)
    return o.cmp(scan(a,blocks),scan(b,blocks))


def read_back(value, blocks):
    """Give each new minimum height its own block and restart the height path."""
    plan = []
    stack = [(p,0,()) for p in reversed(value)]
    while stack:
        p,parent,path = stack.pop()
        j = p.level
        if not path or j<=path[0]:
            plan.append(Unit(parent,0,blocks[j-1] if j else ()))
            path = (j,len(plan))
        else:
            depth = j-path[0]
            plan.append(Unit(parent,path[depth]))
            path = path[:depth+1]+(len(plan),)
        stack.extend((q,len(plan),path) for q in reversed(o.children(p)))
    return tuple(plan)


def quick(plan: Plan, h: int) -> Row:
    blocks = alphabet(plan)
    return materialize(read_back(scan(plan,blocks),blocks),h)

def normalize(s: Row, *, verify=True) -> Row | None:
    h = validate(s)
    if not s:
        return ()
    if h<3:
        from partial import two_row
        return two_row(s)
    plan = partition(s)
    if plan is None:
        return None
    result = quick(plan,h)
    if verify:
        assert standard(result)
        other = partition(result)
        assert other is not None and compare(plan,other)==0
    return result


def raised_pair(s: Row) -> Row | None:
    """The two four-column examples of layers-scan, section 6 (zero padding)."""
    if len(s)!=4 or len(s[0])<3:
        return None
    h = len(s[0])
    if (s[:3]==(same(0,0,h),same(1,1,h),same(2,3,h))
            and s[3][0] in (1,2) and s[3][1:]==same(1,2,h-1)):
        return following(following(diagonal(h,1)))
    return None


if __name__=='__main__':
    import argparse
    from parents import parse,fmt
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('columns',nargs='+')
    s=parse(' '.join(parser.parse_args().columns))
    result=normalize(s)
    if result is None:
        result=raised_pair(s)
    print('UNKNOWN' if result is None else fmt(result))
