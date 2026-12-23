"""Second implementation of the rank calculation, without splitting columns.

Exposes all prefix states for proof checks. This deliberately uses consecutive
regular levels, all cuts, and complete letter counts. For large inputs use
normalize.rank, which uses neither recursion nor a dense prefix archive.
See tower-raw.zh-CN.md and tower-width.zh-CN.md.
"""

from collections import Counter
from importlib import import_module
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
o = import_module("bms-two-row.tower_ordinals")
ONE, ZERO, HEAD = o.ONE, o.ZERO, None


class RawScanner:
    """For validated two-row input with the original parent indices."""

    def __init__(self, row, *, verify=True):
        self.row = row
        self.verify = verify
        self.states = {}
        self.steps = {}
        self.at = {}
        self.counts = Counter()

    def _marks(self, opened, i, p):
        """Track the trial path using actual letters in the base registers."""
        base, top = opened[:-1], opened[-1]
        self._compute(base, i-1)
        old = self.states[base, i-1]
        j = p
        marks = {}
        for v in range(p-1, top, -1):
            if -v in old[j]:
                marks[v] = self._compute(base+(v,), i, len(opened))
                self.counts["markers"] += 1
            if -v in old[j] or v in old[j]:
                j = v
        return marks

    def _compute(self, opened, i, trial=0):
        top = opened[-1] if opened else 0
        if i == top:
            self.states[opened, i] = {}
            return ZERO
        key = opened, i, trial
        if key in self.steps:
            return self.steps[key]
        self._compute(opened, i-1)
        old = self.states[opened, i-1]
        p, q = self.row[i-1]
        closed = raised = 0
        marks = {}
        extra = ZERO
        weight = ONE
        if trial:
            weight = o.regular(trial)
        elif q and q in opened:
            raised = q
            weight = o.regular(opened.index(q)+1)
            if q == top:
                extra = weight
                marks = self._marks(opened, i, p)
        else:
            closed = q

        # Start as L_p. At a closed q switch to H_{p,q} on the old prefix.
        flow = {p: weight}
        new = {}
        records = {}
        boundary = ZERO
        for t in range(i-1, top-1, -1):
            if t == closed and t:
                flow = {-t: ONE}
            if t in marks:
                extra = o.maximum(extra, marks[t])
            if t == 0:
                boundary = flow[0]
                break
            raw = o.maximum(flow.get(t, ZERO), flow.get(-t, ZERO))
            if t == top:
                boundary = o.maximum(raw, extra)
                break
            word = old[t]
            if raw:
                self.counts["triggers"] += 1
                actual = raw
                star = ZERO
                if -t in flow:
                    star = self._compute(opened+(t,), i, trial)
                    actual = o.collapse(word[HEAD], star, len(opened)+1,
                                        raw, verify=self.verify)
                    self.counts["fold" if actual == raw else "jump"] += 1
                after = {a: o.mul(c, actual) for a, c in word.items()}
                flow = {a: c for a, c in after.items() if a is not HEAD}
                records[t] = (raw, star, actual)
                if self.verify:
                    self._verify_trigger(t, i, word, after, raw, star, actual)
            else:
                after = word.copy()
                for a, c in flow.items():
                    after[a] = o.add(after.get(a, ZERO), c)
            if extra:
                after[top] = o.add(after.get(top, ZERO), extra)
            if closed and t > closed and closed >= top:
                after[-closed] = o.add(after.get(-closed, ZERO), ONE)
            if self.verify:
                self._verify_counts(t, i, after)
            new[t] = after

        if not trial:
            first = {HEAD: weight}
            if p >= top:
                first[p] = weight
            if closed and closed >= top:
                first[-closed] = ONE
            if raised and raised == top:
                first[top] = o.maximum(weight, first.get(top, ZERO))
            new[i] = first
            self.states[opened, i] = new
            if top and self.verify:
                assert o.cmp(new[top+1].get(top, ZERO), boundary) >= 0
        if self.verify:
            assert 0 < i-top
            assert o.width(boundary) <= 1 << (i-top-1)
        self.at[key] = records
        self.steps[key] = boundary
        return boundary

    def _verify_trigger(self, t, i, old, new, raw, star, actual):
        bound = 1 << (i-t-1)
        assert o.width(raw) <= bound
        assert o.width(star) <= bound
        if star and actual != raw:
            assert o.cmp(actual, old[HEAD]) > 0
            if i-t > 1:
                assert o.width(actual) <= bound + bound//2
                for a in old.values():
                    if o.cmp(a, actual) >= 0:
                        prefix = o.omega(tuple(c for c in o.log(a)
                                               if o.cmp((c,), actual) >= 0))
                        assert o.width(prefix) <= bound//2
                        self.counts["retained"] += 1
        self._verify_counts(t, i, new)

    @staticmethod
    def _verify_counts(t, i, word):
        for c in word.values():
            assert o.width(c[:1]) <= 1 << (i-t)

    def value(self):
        result = ZERO
        for i in range(1, len(self.row)+1):
            result = o.add(result, self._compute((), i))
        if self.verify:
            assert o.width(result) < 1 << len(self.row)
        return result


def evaluate(row, *, verify=True):
    return RawScanner(row, verify=verify).value()
