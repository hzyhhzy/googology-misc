"""Certified cases for marked parent tables of arbitrary height; None means unknown.

No calls to the conjectural graded calculation. Inter-block links and values are
always absolute 1-based addresses, printed without numerical depth recovery.
"""
from __future__ import annotations
import argparse
from functools import lru_cache
from importlib import import_module
from pathlib import Path
import sys
from parents import (Row, fmt, parse, validate, standard, diagonal, control,
                     chain, expand, covers)
from arithmetic import (plus, times_power, exp_omega, graft, concat, next_epsilon,
                        units, log_head, ordinal_sum, times)
from words import (Word, EMPTY, letter, join, repeat, chain_words, eliminate,
                   rename, length, copies, close_first)


def reduce_height(row: Row, h: int) -> Row:
    return tuple(c[:h] for c in row)


def pad(row: Row, h: int) -> Row:
    return tuple(c+(0,)*(h-len(c)) for c in row)


@lru_cache(None)
def two_row(row: Row) -> Row:
    home=str(Path(__file__).resolve().parent.parent)
    if home not in sys.path:
        sys.path.insert(0,home)
    if len(row[0])==1:
        mod = import_module("bms-one-row.normalize")
        return tuple((x,) for x in mod.normalize(c[0] for c in row))
    mod = import_module("bms-two-row.normalize")
    return mod.normalize(row)


def components(row: Row):
    """0-based cuts with no first-row edge across. Endpoints included."""
    out=[len(row)]
    left=len(row)
    for i in range(len(row)-1,-1,-1):
        if row[i][0]:
            left=min(left,row[i][0]-1)
        if left>=i:
            out.append(i)
        left=min(left,i)
    return out[::-1]


def sub(row: Row, i: int, j: int) -> Row:
    """Disconnect all edges to the first i positions. Use only at legal cuts."""
    return tuple(tuple(max(0,x-i) for x in c) for c in row[i:j])


def peak(row: Row):
    """Height of a new maximum on the final column, or zero."""
    return (control(row[-1]) if row and
            control(row[-1])>max((control(c) for c in row[:-1]),default=0)
            else 0)


def limit(h: int, r: int) -> Row:
    return pad(diagonal(r,2),h)


def monochrome(row: Row, answer: Row, key: int=-1):
    return copies(letter(key,len(row[0])),answer)


class Solver:
    def __init__(self, *, use_two=True, verify=True, extra=None):
        self.use_two=use_two
        self.verify=verify
        self.extra=extra
        self.reasons={}
        self.colour_reasons={}
        self.scalar=lru_cache(None)(self._scalar)
        self.colour=lru_cache(None)(self._colour)

    def _scalar(self,row: Row):
        def solved(value, reason):
            if self.verify:
                assert standard(value),(reason,fmt(row),fmt(value))
            self.reasons[row]=reason
            return value
        if not row or standard(row):
            return solved(row,'standard')
        h =len(row[0])
        r =max(map(control,row))
        if r<=2 and self.use_two:
            return solved(pad(two_row(reduce_height(row,max(r,1))),h),'two')
        last=peak(row)
        if last:
            return solved(limit(h,last),'first-peak')
        # A low initial table can replace the first vertex of a program
        # if every later cut there is strictly higher than the entire table.
        d=0
        for i in range(1,len(row)-1):
            d=max(d,control(row[i]))
            if any(0<x<i+1 for c in row[i+1:] for x in c):
                continue
            references=[control(c) for c in row[i+1:] if i+1 in c]
            if references and min(references)>d:
                b=self.scalar(sub(row,i,len(row)))
                if b is not None:
                    return solved(b,'initial')
        if self.extra:
            q=self.extra(self,row)
            if q:
                return solved(*q)
        cuts=components(row)
        if len(cuts)>2:
            a=()
            for s,t in zip(cuts,cuts[1:]):
                b=self.scalar(sub(row,s,t))
                if b is None:
                    break
                a=plus(a,b)
            else:
                return solved(a,'independent')
        if row[-1]==(1,)+(0,)*(h-1):
            a=self.scalar(row[:-1])
            if a is not None:
                return solved(times_power(a,diagonal(h,1)),'repeat')
        if h>=2 and row[-1]==(1,1)+(0,)*(h-2) and all(c[0] for c in row[1:-1]):
            a=self.scalar(row[:-1])
            if a is not None:
                return solved(next_epsilon(a),'epsilon')
        # A whole-program low attachment needs no coloured normal form.
        for i in range(1,len(row)):
            if row[i][0]!=1 or control(row[i])!=1:
                continue
            if any(c[0]<=i and (c[0]!=1 or control(c)!=1)
                   or any(0<x<=i for x in c[1:]) for c in row[i:]):
                continue
            a=self.scalar(row[:i])
            if a is None:
                continue
            b=self.scalar(sub(row,i,len(row)))
            if b is not None:
                return solved(times_power(a,b),'graft')
        passive=self._passive(row)
        if passive:
            z,c,q=passive
            v=self.scalar(q)
            y=self.scalar(c)
            if v is not None and y is not None:
                return solved(times(plus(diagonal(h,1),v),y),
                              'passive')
        w=self.colour(row)
        if w is not None:
            return solved(length(w),'colours')
        if h>1:
            b=self._letters(row)
            if b is not None:
                return solved(b,'external-letters')
        self.reasons[row]='unknown'
        return None

    def _colour(self,row: Row):
        """Return a mutually embeddable word over labels -i of physical roots."""
        def solved(w,reason):
            if self.verify:
                assert set(w.counts)=={-i for i,c in enumerate(row,1) if not c[0]}
            self.colour_reasons[row]=reason
            return w
        if not row:
            return solved(EMPTY,'empty')
        h=len(row[0])
        if standard(row):
            w=EMPTY
            i=1
            for t in units(row):
                w=join(w,monochrome(row,t,-i))
                i+=len(t)
            return solved(w,'standard')
        if self.use_two and max(map(control,row))<=2 and all(c[0] for c in row[1:]):
            return solved(monochrome(row,self.scalar(row)),'one-colour-two')
        r=peak(row)
        if r and len(components(row))==2:
            v=chain_words(letter(-i,h) for i,c in enumerate(row,1) if not c[0])
            return solved(copies(v,limit(h,r)),'connected-peak')
        if row[-1]==(1,)+(0,)*(h-1):
            w=self.colour(row[:-1])
            if w is not None:
                return solved(repeat(w,diagonal(h,1)),'repeat')
        if h>=2 and row[-1]==(1,1)+(0,)*(h-2):
            w=self.colour(row[:-1])
            if w is not None:
                return solved(close_first(w,-1),'close-first')
        passive=self._passive(row)
        if passive:
            z,c,q=passive
            v=self.colour(q)
            y=self.scalar(c)
            if v is not None and y is not None:
                labels={i:i-1 for i in v.counts}
                return solved(copies(join(letter(-1,h),rename(v,labels)),y),'passive')
        w=self._partition(row)
        if w is not None:
            return solved(w,'blocks')
        self.colour_reasons[row]='unknown'
        return None

    @staticmethod
    def _passive(row: Row):
        """An independent interval immediately after the only surviving root."""
        if len(row)<3 or row[1][0]:
            return None
        for j in range(len(row)-1,1,-1):
            if not all(not x or x>1 for c in row[1:j] for x in c):
                continue
            if not all(c[0] and all(x<=1 or x>j for x in c) for c in row[j:]):
                continue
            c=row[:1]+tuple(tuple(x-(j-1) if x>j else x for x in a) for a in row[j:])
            return j,c,sub(row,1,j)

    def _letters(self,row: Row):
        h=len(row[0])
        n=len(row)
        # An external letter that has higher outgoing pointers must never be
        # chosen as the target of a higher pointer by the relative program.
        for i in range(1,n-1):
            if any(c[0]>i and any(0<x<=i for x in c[1:]) for c in row[i:]):
                continue
            roots={-(j-i):c for j,c in enumerate(row[i:],i+1) if c[0]<=i}
            dominant=max(roots.values(),key=control)
            if control(dominant)<2:
                continue
            if any(c[:control(c)]!=dominant[:control(c)] for c in roots.values()):
                continue
            if any(any(x and i-x in roots and control(roots[i-x])>1 for x in c[1:])
                   for c in row[i:]):
                continue
            rel=sub(row,i,n)
            w=self.colour(rel)
            if w is None:
                continue
            high=rename(w,{z:int(c==dominant) for z,c in roots.items()})
            total=length(high)
            if high.counts[1]!=total:
                continue
            candidate=row[:i]
            for term in units(total):
                t=len(candidate)+1
                candidate=graft(candidate+(dominant,),log_head(term),t)
            if standard(candidate):
                return candidate
        return None

    def _partition(self,row: Row):
        n=len(row)
        # A cut cannot split a higher edge. Lower edges entering a block
        # from a later block must target its first column.
        cuts=[i for i in range(n+1)
              if all(not any(0<x<=i for x in c[1:]) for c in row[i:])]
        if len(cuts)==2:
            return None
        end={0:[]}
        for j in cuts[1:]:
            for i in reversed(cuts):
                if i>=j or i not in end or (not i and j==n):
                    continue
                if any(i+1<c[0]<=j for c in row[j:]):
                    continue
                local=sub(row,i,j)
                w=self.colour(local)
                if w is None and all(c[0] for c in local[1:]):
                    v=self.scalar(local)
                    if v is not None:
                        w=monochrome(local,v)
                if w is None:
                    continue
                labels={-k:(row[i+k-1][0] or -(i+k))
                        for k,c in enumerate(local,1) if not c[0]}
                end[j]=end[i]+[(i+1,rename(w,labels))]
                break
        if n not in end:
            return None
        w=EMPTY
        for t,z in reversed(end[n]):
            w=eliminate(join(z,w),t)
        return w

    def normalize(self,row: Row):
        validate(row)
        return self.scalar(row)


def normalize(row: Row):
    return Solver().normalize(row)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns',nargs='+',help="each column as 110, or 12,12,4")
    args=p.parse_args()
    r=parse(' '.join(args.columns))
    solver=Solver()
    s=solver.normalize(r)
    if s is None:
        print('UNKNOWN')
    else:
        print(fmt(s))
        print('rule',solver.reasons[r])
