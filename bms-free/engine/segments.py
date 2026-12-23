"""Compose a two-row exterior with rooted segments and words over external edges.

Addresses of the returned plan count its units. Colours always use the negative
of the ORIGINAL physical root number. Read segments.zh-CN.md and colours.zh-CN.md.
"""
from __future__ import annotations
from collections.abc import Callable
from functools import lru_cache
from parents import Row, validate, standard, control, diagonal
from arithmetic import units, translate
from partial import sub, two_row
from layers import Unit, Plan, tower, o, partition, alphabet, read_back, materialize, scan
from words import Word, letter, repeat, join, copies, length, EMPTY


@lru_cache(8192)
def standard_plan(s: Row) -> Plan:
    p = partition(s)
    assert p is not None, s
    return p


def expanded(plan: Plan) -> Plan:
    """Expand every standard segment, even when not a basic C."""
    slots, pos = [], [0]
    for p,q,body in plan:
        a,b = pos[p],pos[q]
        offset = len(slots)
        pos.append(offset+1)
        if not body:
            slots.append(Unit(a,b))
            continue
        assert not q
        inner = standard_plan(body)
        slots.append(Unit(a,0,inner[0].block))
        for item in inner[1:]:
            assert item.p
            slots.append(Unit(offset+item.p,offset+item.q if item.q else 0,item.block))
    return tuple(slots)


def print_symbol(value, blocks, h):
    if h == 1:
        return tuple(c[:1] for c in o.columns(value))
    return materialize(read_back(value,blocks),h)


def difference(small, large):
    """Solve small + x = large in the finite ordinal syntax."""
    assert o.cmp(small,large) <= 0
    j = 0
    while j < len(small) and small[j] is large[j]:
        j += 1
    answer = large[j:]
    assert o.add(small,answer) == large
    return answer


class ColourScanner(tower.Scanner):
    """Keep component words in the sweep with no opened addresses."""
    def __init__(self, row, *, colours, symbols, h, **kwargs):
        super().__init__(row,**kwargs)
        self.colours = colours
        self.symbols = symbols
        self.h = h
        self.parts = []

    def _step(self, sweep, words, i, trial):
        out, answer = yield from super()._step(sweep,words,i,trial)
        if not sweep.top and not trial:
            if not self.row[i-1][0]:
                v = letter(self.colours[i],self.h)
                if i in self.weights:
                    v = copies(v,self.symbols(self.weights[i]))
                self.parts.append((i,v))
            else:
                # The leftmost replay starts a whole connected component.
                s = min(t for t in words if t and words[t][None] != out[t][None])
                m = difference(o.log(words[s][None]),o.log(out[s][None]))
                assert m
                items = []
                while self.parts and self.parts[-1][0] >= s:
                    j,v = self.parts.pop()
                    items.append(v)
                assert items and j == s
                z = EMPTY
                for v in reversed(items):
                    z = join(z,v)
                self.parts.append((s,repeat(z,self.symbols(m))))
        return out, answer

    def word(self):
        self.value()
        w = EMPTY
        for _,v in self.parts:
            w = join(w,v)
        return w


class Computation:
    """A unit can carry an arbitrary one-root standard coefficient."""
    def __init__(self, plan: Plan, h: int, colours=None, *, verify=False):
        self.plan = plan
        self.h = h
        self.blocks = alphabet(*(standard_plan(u.block) for u in plan if u.block))
        self.symbols = lru_cache(None)(lambda v: print_symbol(v,self.blocks,h))
        # Use the same label list for all coefficients in one computation.
        coeff = {u.block: None for u in plan if u.block}
        for b in coeff:
            assert all(c[0] for c in b[1:]) and not b[0][0]
            coeff[b] = scan(standard_plan(b),self.blocks,verify=verify)
            assert len(coeff[b]) == 1
        self.coefficients = coeff
        row, pos, seeds, labels = [], [0], {}, {}
        for i,(p,q,b) in enumerate(plan,1):
            row.append((pos[p],0))
            pos.append(len(row))
            if not p and colours is not None:
                labels[len(row)] = colours[i]
            if b:
                assert not q
                seeds[len(row)] = coeff[b]
            if q:
                row.append((pos[-1],pos[q]))
        opts = dict(seeds=seeds,reserve=len(self.blocks),verify=verify)
        if colours is None:
            self.machine = tower.Scanner(tuple(row),**opts)
        else:
            self.machine = ColourScanner(tuple(row),colours=labels,
                                         symbols=self.symbols,h=h,**opts)

    def scalar(self):
        return self.symbols(self.machine.value())

    def word(self):
        return self.machine.word()


def chunks(row: Row, scalar: Callable, colour: Callable, *, use_words=True):
    """Find composable pieces. Recursion only requests strictly shorter rows."""
    n = len(row)
    last = [0]*(n+1)
    high = [0]*(n+1)
    for k,c in enumerate(row,1):
        for d,x in enumerate(c):
            if x:
                last[x] = k
                if d:
                    high[x] = k
    tail = {n:(n,None)}
    for i in range(n-1,-1,-1):
        if control(row[i]) > 2:
            continue
        if i+1 in tail:
            tail[i] = (i+1,None)
            continue
        exposed = 0
        rooted = control(row[i]) <= 1
        mixed = False
        protected = False
        for j in range(i+1,n+1):
            c = row[j-1]
            if c[0] <= i:
                if control(c) > 2:
                    break
                if j > i+1:
                    rooted = False
                if control(c) == 2 and high[j]:
                    protected = True
            elif any(0<x<=i for x in c[1:]):
                mixed = True
            if mixed or (not rooted and (not use_words or protected)):
                break
            if j == i+1:
                continue
            exposed = max(exposed,last[j])
            if exposed>j or j not in tail or (not i and j==n):
                continue
            if rooted:
                local = sub(row,i,j)
                y = scalar(local)
                if y is not None:
                    assert y and all(col[0] for col in y[1:])
                    tail[i] = (j,y)
                    break
            if use_words and not protected and last[i+1]<=j:
                w = colour(sub(row,i,j))
                if w is not None:
                    tail[i] = (j,w)
                    break
    if 0 not in tail:
        return None
    result = []
    i = 0
    while i<n:
        j,piece = tail[i]
        result.append((i,j,piece))
        i = j
    return result


def assemble(row: Row,pieces):
    """Realize word powers by adding one seeded low instruction per CNF term."""
    plan = []
    addr = {0:0}
    colours = {}
    def put(k,body=()):
        c = row[k-1]
        p,q = addr[c[0]],addr[c[1]] if len(c)>1 else 0
        plan.append(Unit(p,q,body))
        if not p:
            colours[len(plan)] = -k
    def emit(i,w):
        if w.kind=='letter':
            put(i-next(iter(w.counts)))
        elif w.kind=='join':
            emit(i,w.left)
            emit(i,w.right)
        elif w.kind=='power':
            start = len(plan)+1
            emit(i,w.left)
            for piece in units(w.power):
                plan.append(Unit(start,0,piece))
        else:
            raise ValueError('empty relative word')
    for i,j,body in pieces:
        if isinstance(body,Word):
            emit(i,body)
        else:
            addr[i+1] = len(plan)+1
            put(i+1,body or ())
    return tuple(plan),colours


def decompose(row,scalar,colour,*,use_words=True):
    cuts = chunks(row,scalar,colour,use_words=use_words)
    if cuts is None:
        return None
    p,colours = assemble(row,cuts)
    return p,colours,('word-slots' if any(isinstance(b,Word) for i,j,b in cuts)
                      else 'rooted-slots')


def colour_two(row: Row):
    if not row:
        return EMPTY
    h = len(row[0])
    assert max(map(control,row)) <= 2
    plan = tuple(Unit(c[0],c[1] if h>1 else 0) for c in row)
    labels = {i:-i for i,c in enumerate(row,1) if not c[0]}
    return Computation(plan,h,labels,verify=True).word()
