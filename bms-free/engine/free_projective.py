"""Recursive projections on ordered high-parent trees with ancestral low targets.

See free-projective.zh-CN.md and free-projective-proof.zh-CN.md.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple
from free_bms import Row, parse, fmt, validate
from free_fan import o, KAPPA
from free_open import E, finish
from free_open_high import lift
from free_port_marks import Data
from free_port import Answer, ONE, scale
from free_activity import last

# depth: number of fixed outer variables at which the final sup can still
# be approached. Closed endpoints are fixed at every depth.
CLOSED = 1 << 50
D = -1


class End(NamedTuple):
    value: tuple = ()
    depth: int = CLOSED

    def opened(self, n):
        return End(self.value, min(self.depth, n))

    def close(self, n):
        return End(self.value) if self.depth >= n else self

    def add(self, b):
        if self.depth == CLOSED:
            return End(o.add(self.value, b.value), b.depth)
        q = self.value[-1:]
        k = o.cmp(b.value, q)
        if k < 0:
            return self
        if k == 0:
            return End(self.value, max(self.depth, b.depth))
        return End(o.add(self.value[:-1], b.value), b.depth)

    def leading(self):
        """Upper endpoint of the leading exponents of positive values."""
        e = o.log(self.value)
        if self.depth == CLOSED or len(self.value) > 1:
            return End(e)
        if e[-1:] == o.ONE:
            return End(e[:-1])
        assert e
        return End(e, self.depth)

    def mul(self, a):
        if not self.value:
            return self
        if not a.value:
            return self
        e = self.leading().add(a)
        return End(o.omega(e.value), e.depth)

    def advance(self, m):
        """Equation (2) of the proof, for input weights <= the initial head."""
        if not m.value:
            return self
        k = o.level(self.value)
        if o.level(m.value) <= k:
            return self.mul(m)
        assert o.level(m.value) == k + 1 and len(m.value) == 1
        a = o.eps(self.value)
        p = a[0].body if a else ()
        if self.depth != CLOSED and a == self.value:
            assert p
            order = o.cmp(m.value, p[-1:])
            if order < 0:
                return self
            if order == 0:
                return End(self.value, max(self.depth, m.depth))
            p = p[:-1]
        q = o.add(p, m.value)
        e = o.support(q, k + 1)
        assert not e or o.level(e) < k or o.cmp(e[0].body, q) < 0
        return End((o._term(k, q),), m.depth)


ZERO = End()
UNIT = End(o.ONE)


def big(a, b):
    k = o.cmp(a.value, b.value)
    return a if k > 0 or k == 0 and a.depth >= b.depth else b


class Plan(NamedTuple):
    paths: dict
    gaps: dict
    links: dict
    last: dict


@lru_cache(16384)
def plan(p, s=1):
    """Resolve live paths, independent intervals and low links to siblings.

    high is the actual high-parent path. paths includes a receiver between
    two siblings when the younger one sends low instructions to the older.
    Only the accepted plan is used by the evaluator.
    """
    if not 1 <= s <= len(p) or len(p[0]) != 2:
        return
    if s > 1 and p[s - 1] not in ((0, 1), (1, 1)):
        return
    cut = 1 if s > 1 else 0
    refs = {u for col in p[s:] for u in col if u > cut}
    high = {s: (s,)}
    place = {s: s}
    rawlast = {s: s}
    link = {}
    loose = []
    for j, (f, g) in enumerate(p[s:], s + 1):
        if cut < f < s or cut < g < s:
            return
        if j in refs:
            if g <= cut:
                return
            high[j] = high[g] + (j,)
            v = j
        elif f <= cut or (g > cut and f in high[g]):
            v = max(s, g)
        elif g <= cut or g in high[f]:
            v = f
            if v > s and g < f:
                loose.append(j)
        else:
            v = g
        place[j] = v
        for a in high[v]:
            rawlast[a] = j
        if f > cut and f not in high[v]:
            if f == s:
                return
            u = p[f - 1][1]
            if u not in high[v]:
                return
            c = high[v][high[v].index(u) + 1]
            if c <= f or f != link.setdefault(c, f):
                return
    # A low leaf can aim at an older sibling while a younger sibling's
    # interval is open. The last such enclosing sibling sends the commands.
    for j in loose:
        f, g = p[j - 1]
        u = p[f - 1][1]
        c = max((i for i in rawlast if f < i < j < rawlast[i] and p[i - 1][1] == u), default=0)
        if c and link.setdefault(c, f) != f:
            return
    paths = {s: (s,)}
    last = {s: s}
    for j in range(s + 1, len(p) + 1):
        if j in refs:
            paths[j] = paths[link.get(j, p[j - 1][1])] + (j,)
        else:
            paths[j] = paths[place[j]]
        for a in paths[j]:
            last[a] = j
    # A linked interval cannot simultaneously return to an older
    # component by a second route.
    for r, b in link.items():
        for j in range(r + 1, last[r] + 1):
            if r not in paths[j] and place[j] not in high[r]:
                if place[j] != b or j in refs or p[j - 1][1] >= b:
                    return
    # Sibling intervals may nest, but not interlace.
    gap = {}
    for r in last:
        j = r + 1
        while j <= last[r]:
            if r not in paths[j] and paths[j][-1] not in paths[r]:
                i = next(t for t in paths[j] if t not in paths[r])
                if i != j or last[i] >= last[r]:
                    return
                gap[r, j] = last[j]
                j = last[j] + 1
            else:
                j += 1
    return Plan(paths, gap, link, last)


def accepts(p, s=1):
    return plan(p, s) is not None


class State(NamedTuple):
    head: End
    mark: End
    both: End
    change: End


def fresh(v, u, depth):
    """New mark count sup_{a<v} a omega^u in a mixed low segment."""
    if not v.value:
        return ZERO
    assert v.value != o.ONE and u.value != o.ONE
    e = v.leading()
    if e.depth == CLOSED and e.value[-1:] == o.ONE:
        q = End(e.value[:-1])
    else:
        q = e.opened(depth)
    a = q.add(u).close(depth)
    return End(o.omega(a.value), a.depth)


def run(p, s, weight, select, *, root=None, lower=False):
    """Compute increments for original steps inside the selected component.

    An independent gap contributes only its total. A linked interval
    contributes a stream of commands and marks, one pair per position.
    root is used only for the last low probe in the terminal theorem.
    """
    assert root is not None or not lower
    cut = 1 if s > 1 else 0
    w = weight if isinstance(weight, End) else End(weight)
    paths, gap, linked, last = plan(p, s)

    @lru_cache(None)
    def needed(r, n):
        return frozenset(g for f, g in p[r:n] if cut < g < r)

    @lru_cache(None)
    def visit(r, n, init, colour, depth, env):
        x = init
        c = UNIT if colour == D else ZERO
        z = x.add(c)
        count_root = r != s and p[r - 1][0] == colour
        k = o.level(x.value)
        after = r
        weights = dict(env)
        out = [State(x, c, z, x if count_root else ZERO)]
        for j in range(r + 1, n + 1):
            if j <= after:
                continue
            f, g = p[j - 1]
            if linked.get(j) == r:
                after = min(n, last[j])
                args = tuple((a, weights[a]) for a in sorted(needed(j, after)))
                # Only the earlier sibling's root receives instructions.
                # Its other colours may be interspersed arbitrarily.
                feed = visit(j, after, init, r, depth, args)
                piece = visit(j, after, init, colour, depth, args)
                assert len(feed) == len(piece) == after - j + 1
                for i, (aa, bb) in enumerate(zip(feed, piece), j):
                    u, v = aa.change, bb.change
                    if u.value:
                        x = x.mul(u)
                        c = big(c.mul(u), fresh(v, u, depth))
                        z = big(x, c)
                        inc = z if count_root else c
                    else:
                        c = c.add(v)
                        z = z.add(v)
                        inc = v
                    if colour == D and p[i - 1][1] == p[r - 1][1]:
                        c = c.add(UNIT)
                        z = z.add(UNIT)
                    out.append(State(x, c, z, inc))
                continue
            if (r, j) in gap:
                after = gap[r, j]
                assert after < n
                # One projection lower, such a stream is an ordinary
                # block of M's, and an independent gap has no effect.
                if j in linked:
                    if linked[j] == colour:
                        args = tuple((a, weights[a]) for a in sorted(needed(j, after)))
                        v = visit(j, after, weights[g], colour, depth, args)[-1]
                        u = v.both if f == colour else v.mark
                        c = c.add(u)
                        z = z.add(u)

                elif g == p[r - 1][1]:
                    args = tuple((a, weights[a]) for a in sorted(needed(j, after)))
                    v = visit(j, after, init, colour, depth, args)
                    b = v[-1]
                    u = b.both if f == colour else b.mark
                    c = c.add(u)
                    z = z.add(u)

                continue
            picked = (not f and j in colour) if isinstance(colour, frozenset) else f == colour
            active = f == r
            y = x
            if g < r and f <= r:
                u = (
                    w
                    if root is not None and j == len(p)
                    else weights[g] if g > cut else w if g else UNIT
                )
                if f < r:
                    inc = u if picked else ZERO
                    c = c.add(inc)
                else:
                    y = x.mul(u)
                    c = c.mul(u)
                    inc = c
            elif g == r and f <= r:
                if f == r:
                    y = x.advance(End(o.regular(k + 1)))
                    c = c.mul(y)
                else:
                    if picked:
                        c = big(c, x)
                    c = c.mul(UNIT)
                inc = c
            else:
                child = paths[j][paths[j].index(r) + 1]
                assert child < j

                def enter(t, mark, level):
                    # Old openings referenced by skipped leaves remain low weights.
                    args = tuple((a, t if a == r else weights[a]) for a in sorted(needed(child, j)))
                    if mark != D and all(u.depth == CLOSED for _, u in args):
                        level = 0
                    return visit(child, j, t, mark, level, args)[-1].change

                m = enter(End(o.regular(k + 1)), r, depth)
                active = bool(m.value)
                y = x.advance(m)
                if g > r and picked:
                    c = big(c, x)
                if c.value:
                    if lower and j == len(p):
                        h = (y if o.level(m.value) > k else m) if active else w
                    elif active:
                        a = enter(y.opened(depth), D, depth + 1).close(depth)
                        step = y if o.level(m.value) > k else m
                        h = big(step, a)
                    else:
                        h = enter(x, D, depth)
                        if g == r:
                            h = h.add(UNIT)
                    assert h.value
                    c = c.mul(h)
                inc = c
            if active:
                z = big(y, c)

                if count_root:
                    inc = z
            else:
                z = z.add(inc)

            # At a returning high leaf the current trial omits its own last
            # marker D. Older leaves contribute both the low packet and a D.
            if colour == D and g == p[r - 1][1]:
                c = c.add(UNIT)
                z = z.add(UNIT)

            x = y
            out.append(State(x, c, z, inc))
        return tuple(out)

    if root is not None:
        assert s == 1 and p[-1][1] == 0 and p[-1][0] >= root > 1
        assert not linked
        a = visit(root, len(p), w, select, 0 if w.depth == CLOSED else 1, ((1, w),))
    else:
        a = visit(s, len(p), w, select, 0, ())
    visit.cache_clear()
    needed.cache_clear()
    return a


@lru_cache(8192)
def evaluate(p, s=1, d=None, select=None):
    if not accepts(p, s):
        return
    if select is None:
        select = 1 if s > 1 else 0
    if d is None:
        d = E if s > 1 else ONE
    w = o.read_standard(d)
    assert len(w) == 1 and (s == 1 or w == o.eps(w))
    a = run(p, s, w, select)[-1]
    assert all(v.depth == CLOSED for v in a)
    return Data(
        o.encode(a.head.value),
        o.encode(a.mark.value),
        o.encode(a.both.value),
        o.encode(o.eps(a.head.value)),
    )


def direct(p):
    if a := evaluate(p):
        return Answer(a.both, a.head)


def projection(p: Row, marks):
    """marks is a validated subset of one-based low-zero positions."""
    m = frozenset(marks)
    if a := evaluate(p, select=m - {1}):
        return a.both if 1 in m else a.mark


def red(p, s=2, x=None):
    if s == 2:
        x = ONE
    if x and (v := evaluate(p, s)):
        n = v.both if p[s - 1][0] else v.mark
        return finish(lift(o.read_standard(n)), o.read_standard(x))


def solve(p, s=2, n=None, x=None):
    if s == 2:
        n = x = ONE
    if not n or not x or not (y := red(p, s, x)) or y == x:
        return
    if not all(f for f, g in p[s - 1 :]):
        q = p[: s - 1] + tuple((f or 1, g) for f, g in p[s - 1 :])
        if red(q, s, x) != y:
            if last(p) != len(p):
                return
            z = o.read_standard(y)
            if z != o.eps(z):
                return
            t = z[0].body[-1:]
            if o.cmp(t, KAPPA) <= 0:
                return
            w = lift(o.read_standard(evaluate(q, s).both))
            if o.cmp(o.eps(w)[0].body, o.relocate(t, 1, 2)) >= 0:
                return
    return Answer(scale(n, x, y), y)


if __name__ == "__main__":
    from sys import argv

    p = parse(" ".join(argv[1:]))
    validate(p)
    b = direct(p) or solve(p)
    a = b.x if b else red(p)
    print("X", fmt(a) if a else "OUTSIDE")
    print("N", fmt(b.n) if b else "UNKNOWN")
