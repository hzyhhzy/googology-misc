"""Finite rank algorithm for private high leaves, including arbitrary crossings.

The public functions in normalize.py split the marked input before evaluation.
See tower-scan.zh-CN.md, tower-pulse.zh-CN.md and tower-copy.zh-CN.md.
"""

from importlib import import_module
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
ordinals = import_module("bms-two-row.tower_ordinals")
ONE, ZERO = ordinals.ONE, ordinals.ZERO
maximum, add, mul = ordinals.maximum, ordinals.add, ordinals.mul
regular, collapse = ordinals.regular, ordinals.collapse
HEAD = None


class _Sweep:
    """One tuple of opened targets. Each query asks for a single increment."""

    def __init__(self, opened):
        self.opened = opened
        self.top = opened[-1] if opened else 0
        self.end = self.top
        self.words = {self.top: {}}
        self.steps = {}
        self.before_trial = {}
        self.trials = {}


class Scanner:
    """Compute a rank from a split row. All addresses are 1-based.

    Give the distinct high targets one regular each in address order.
    Inserting unused levels is harmless. A target whose first-row parents
    all precede the boundary cannot affect computations inside it.
    """

    def __init__(self, row, *, verify=False, reduce=True, physical=False,
                 algebra=ordinals, weights=None, reserve=0, seeds=None):
        self.row = row
        self.algebra = algebra
        self.verify = verify
        self.reduce = reduce
        # Optional low instructions without incoming pointers.  Levels
        # 1,...,reserve belong to the parameter syntax, below all openings.
        self.weights = dict(weights or {})
        self.reach = [0] * (len(row)+1)
        self.used = set()
        for p, q in row:
            self.used.add(p)
            if q:
                self.used.add(q)
                self.reach[q] = max(self.reach[q], p)
        for i, w in self.weights.items():
            if (not 1 <= i <= len(row) or i in self.used or row[i-1][1]
                    or len(w) != 1 or algebra.level(w) > reserve):
                raise ValueError("invalid weight or incoming edge to a weighted instruction")
        # A seed stands for an entire one-root segment whose only port
        # is its first column. See ../proofs/segments.zh-CN.md.
        for i, w in (seeds or {}).items():
            if (not 1 <= i <= len(row) or i in self.weights or row[i-1][1]
                    or len(w) != 1 or algebra.level(w) > reserve):
                raise ValueError("invalid rooted segment")
            self.weights[i] = w
        self.levels = {s: reserve + (s if physical else k)
                       for k, s in enumerate((t for t, p in enumerate(self.reach) if p), 1)}
        self.sweeps = {}

    def _get(self, opened):
        if self.reduce and len(opened) > 1:
            top = opened[-1]
            opened = tuple(s for s in opened[:-1] if self.reach[s] >= top) + (top,)
        if opened not in self.sweeps:
            self.sweeps[opened] = _Sweep(opened)
        return self.sweeps[opened]

    def _inner_highs(self, base, i, p, s):
        """High receptions on a trial L_p at the base (s still closed)."""
        low, high = {}, {}
        for j in range(s+1, i):
            a, b = self.row[j-1]
            if b and b not in base:
                high[b] = j
            else:
                low[a] = j
        cut = p
        for t in range(p-1, s, -1):
            if high.get(t, 0) >= cut:
                yield t
                cut = t
            elif low.get(t, 0) >= cut:
                cut = t

    def _step(self, sweep, words, i, trial):
        """Read one physical column, yielding any required subsidiary queries."""
        opened, top = sweep.opened, sweep.top
        algebra = self.algebra
        p, q = self.row[i-1]
        low_carrier = not q and not trial
        marks = {}
        floor = ZERO
        if trial:
            weight, q = algebra.regular(self.levels[trial]), 0
        elif q and q in opened:
            weight = algebra.regular(self.levels[q])
            if q == top:
                floor = weight
                # The trial replaces the last opening s by v>s. Compute
                # with v's regular, then return to the regular for s.
                base = opened[:-1]
                for v in self._inner_highs(base, i, p, q):
                    a = yield base+(v,), i, v
                    marks[v] = algebra.relocate(a, self.levels[v], self.levels[q])
            q = 0
        else:
            weight = self.weights.get(i, algebra.ONE)

        target = q or p
        key = -q if q else p
        answer = ZERO
        # Words and their cell maps are immutable once returned by this step.
        out = {} if trial else words.copy()
        if target >= top:
            carry = {}
            for t in reversed(words):
                old = words[t]
                if t in marks:
                    floor = maximum(floor, marks[t])
                if not t:
                    # Only here must the entire ordered sum be retained.
                    amount = weight if not target else carry[0]
                    out[0] = {0: add(old.get(0, ZERO), amount)}
                    break
                if t > target:
                    if trial:
                        continue
                    new = old.copy()
                    new[key] = maximum(old.get(key, ZERO), weight)
                elif t < target and t not in carry and -t not in carry:
                    if t == top:
                        break
                    if trial:
                        continue
                    new = old.copy()
                    for u, count in carry.items():
                        if u is not HEAD:
                            new[u] = maximum(old.get(u, ZERO), count)
                else:
                    high = q if t == target else -t in carry
                    raw = (weight if t == target else
                           maximum(carry.get(t, ZERO), carry.get(-t, ZERO)))
                    if high:
                        star = yield opened+(t,), i, trial
                        m = algebra.collapse(old[HEAD], star, self.levels[t], raw,
                                             verify=self.verify)
                    else:
                        m = raw
                    if t == top:
                        answer = maximum(m, floor)
                        break
                    new = {u: algebra.mul(count, m) for u, count in old.items()}
                    carry = new
                    target = t
                if floor:
                    new[top] = maximum(new.get(top, ZERO), floor)
                if not trial:
                    out[t] = new
        if low_carrier and i in self.used:
            out[i] = {HEAD: weight}
            if p >= top:
                out[i][p] = weight
        return out, answer

    def _query(self, opened, end, trial):
        sweep = self._get(opened)
        stop = end-1 if trial else end
        while sweep.end < stop:
            i = sweep.end+1
            p, q = self.row[i-1]
            if q and q < sweep.top < p and q not in sweep.opened:
                # Only an earlier opening replaced by this target (or one
                # between q and top) can ask for a trial on this prefix.
                sweep.before_trial[i] = sweep.words
            new, m = yield from self._step(sweep, sweep.words, i, 0)
            sweep.words = new
            sweep.steps[i] = m
            sweep.end = i
        if not trial:
            return sweep.steps.get(end, ZERO)
        key = end, trial
        if key not in sweep.trials:
            words = (sweep.words if sweep.end == stop else
                     sweep.before_trial[end])
            _, m = yield from self._step(sweep, words, end, trial)
            sweep.trials[key] = m
        return sweep.trials[key]

    def value(self):
        """Trampoline for the strictly increasing sequence of cut positions."""
        pending = [self._query((), len(self.row), 0)]
        answer = None
        while pending:
            try:
                job = pending[-1].send(answer)
            except StopIteration as done:
                pending.pop()
                answer = done.value
            else:
                pending.append(self._query(*job))
                answer = None
        return self.sweeps[()].words[0].get(0, ZERO)


def evaluate(row, *, verify=False, reduce=True, algebra=ordinals):
    """Input must have private high leaves. Call normalize.rank for raw input."""
    return Scanner(row, verify=verify, reduce=reduce, algebra=algebra).value()
