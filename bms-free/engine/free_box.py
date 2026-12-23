"""Move incoming top-row edges off an isolated interval of an unrestricted table."""
from __future__ import annotations
from dataclasses import dataclass
from free_bms import Column, Row, validate, parse, matrix_text


def ranges(p: Row):
    """All possible (first,last) intervals with at least one incoming edge."""
    n=len(p)
    h=len(p[0]) if n else 0
    if h<=1:
        return
    for b in range(1,n):
        targets=set()
        top=set()
        for c in p[b:]:
            targets.update(x for x in c[:-1] if x<=b)
            if 0<c[-1]<=b:
                top.add(c[-1])
        if top:
            a=max(top)
            if not targets or max(targets)<a:
                yield a,b


@dataclass(frozen=True)
class Box:
    p: Row
    a: int
    b: int

    def valid(self, *, witness=True):
        if not 1<=self.a<=self.b<=len(self.p) or len(self.p[0])<2:
            return False
        active=False
        for c in self.p[self.b:]:
            if any(self.a<=x<=self.b for x in c[:-1]):
                return False
            if self.a<c[-1]<=self.b:
                return False
            if c[-1]==self.a:
                active=True
        return active or not witness

    def run(self, *, witness=True):
        if not self.valid(witness=witness):
            raise ValueError("only top-row links to the first column may cross into the interval")
        p,a,b=self.p,self.a,self.b
        h=len(p[0])
        out=list(p[:b])+[(0,)*h]
        first=list(range(b+1))
        for c in p[b:]:
            u=len(out)+1
            translated=tuple(first[x] for x in c)
            first.append(u)
            if c[-1]!=a:
                out.append(translated)
                continue
            out.append(translated[:-1]+(p[a-1][-1],))
            out.extend(tuple(x+u-a if x>=a else x for x in q) for q in p[a:b])
            out.append((b+1,)+(0,)*(h-1))
        first.append(len(out)+1)
        return tuple(out),tuple(first)

    def result(self):
        return self.run()[0]


def windows(p: Row):
    """Use a box only through j, allowing further users of its first column."""
    if not p or len(p[0])<2:
        return
    for j in range(2,len(p)):
        later=max((x for c in p[j:] for x in c if x<=j),default=0)
        if not later or later==j:
            continue
        for a,b in ranges(p[:j]):
            if later==a:
                yield a,b,j


def window(p: Row,a: int,b: int,j: int):
    if not b<j<=len(p) or any(a<x<=j for c in p[j:] for x in c):
        raise ValueError("later edges must avoid the interior of the window")
    q=Box(p[:j],a,b).result()
    delta=len(q)-j
    return q+tuple(tuple(x+delta if x>j else x for x in c) for c in p[j:])


def bypass(p: Row) -> Row:
    """Eliminate all top edges into columns with no lower incoming edge.

    For single-column intervals the old top-row depth of every source
    drops by at least one for each redirected edge. Inserted columns have
    no positive top entry, so this loop needs no size or time cutoff.
    """
    if not p or len(p[0])<2:
        return p
    while True:
        targets={c[-1] for c in p if c[-1]}
        targets.difference_update(x for c in p for x in c[:-1])
        if not targets:
            return p
        a=max(targets)
        p=Box(p,a,a).result()


if __name__=='__main__':
    from argparse import ArgumentParser
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('columns',nargs='+')
    args=cli.parse_args()
    try:
        p=parse(' '.join(args.columns))
        validate(p)
        for a,b in ranges(p):
            print(a,b,matrix_text(Box(p,a,b).result()))
    except ValueError as err:
        cli.error(str(err))
