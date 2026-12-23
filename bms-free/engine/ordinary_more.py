"""Additional finite certificates. These rules do not assume row extensibility."""
from __future__ import annotations
from typing import NamedTuple
from parents import Row, standard, natural, depths
import ordinary_uniform as un
import ordinary_double as db
import ordinary_under as ud
import ordinary_forest as fr
import ordinary_cap as cap


class Proof(NamedTuple):
    rule:str
    first:object
    rest:un.Certificate

    @property
    def result(self):
        return self.rest.result

    def trace(self):
        yield self.rule,self.first.result
        src=self.first.result
        for step in self.rest.steps:
            if step.result!=src:yield step.rule,step.result
            src=step.result

    def verify(self,p:Row,k=2):
        assert self.first.verify(p,k)
        assert un.check(self.first.result,self.rest,again=True)
        assert standard(self.result) and natural(depths(self.result))==self.result
        return True


def changes(p:Row,*,include_short=True,repeat=True):
    if include_short:
        z=cap.cap(p)
        if z:yield 'two-top-roots',z
        for w in fr.forests(p):yield 'forest-'+w.mode,w
    for w in ud.windows(p):yield 'low-attachment',w
    for w in db.splits(p):yield 'split-from-copy',w
    if repeat:
        for w in db.doubles(p):yield 'second-copy',w


def search(p:Row,*,include_short=True,check=False):
    seen=set()
    for rule,w in changes(p,include_short=include_short):
        q=w.result
        if q in seen:continue
        seen.add(q)
        cert=un.search(q,nodes=16,depth=2) if rule=='second-copy' else un.search(q)
        if cert:
            answer=Proof(rule,w,cert)
            if check:assert answer.verify(p)
            return answer
    for rule,w in changes(p,include_short=include_short):
        cert=un.search(w.result,nodes=55,depth=4,width=max(18,2*len(p)))
        if cert:
            answer=Proof(rule,w,cert)
            if check:assert answer.verify(p)
            return answer
