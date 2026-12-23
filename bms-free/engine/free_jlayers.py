"""Layered comparison for unrestricted three-row BMS.

See free-jlayers.zh-CN.md. Numbers in p and starts are physical addresses.
R nodes have a turned pair U or are immediately followed by a first S (K).
An S may have R children. The middle parent determines the preorder forest.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from free_bms import Row, expand, fmt, parse, turn, validate
from free_jpacket import U, compare, join, normal, packet, step
from free_triple import H, J, K, O, ONE, box2, turn_at
from free_epsilon import iterate

P = parse("000 111 021")
HEAD = 1 + len(U)


@lru_cache(1)
def limit() -> Row:
    return normal(step(ONE) + ((2, 0, 0), (2, 0, 0)))


def power(a: Row, m: int) -> Row:
    for _ in range(m):
        a = step(a)
    return a


def omega(a: Row) -> Row:
    return normal(step(a) + ((len(a) + 1, 0, 0),))


class Values(NamedTuple):
    start: Row
    r: Row
    z: Row
    y: Row


@lru_cache(256)
def values(layer: int) -> Values:
    if layer < 0:
        raise ValueError("negative layer")
    start = values(layer - 1).z if layer else ONE
    r = omega(start)
    z = normal(step(r))
    y = normal(step(z))
    return Values(start, r, z, y)


@lru_cache(256)
def fixed(layer: int) -> bool:
    y = values(layer).y
    return iterate(ONE, y) == y


@lru_cache(1024)
def weight(kind: str, layer: int, d: int = 0) -> Row:
    v = values(layer)
    if kind == "S":
        return v.z + ((1, 0, 0),)
    if kind == "live":
        return v.r
    if kind == "past":
        return power(v.start, 2 * d + 3)
    if kind == "J":
        return step(v.r)
    raise ValueError(kind)


class Vertex(NamedTuple):
    b: int
    start: int
    stop: int
    parent: int
    layer: int
    depth: int
    path: tuple[int, ...]
    form: str

    @property
    def is_s(self):
        return self.form in ("K", "S")


def status(vertices, v, b):
    t = vertices[b]
    j = v.path.index(b)
    if t.is_s:
        return "S"
    if j + 1 == len(v.path) or vertices[v.path[j + 1]].is_s:
        return "live"
    return "past"


def classify(vertices, v, c):
    _, g, h = c
    if g in v.path:
        if not h:
            return "H"
        if h == g and status(vertices, v, g) == "live":
            return "J"
        raise ValueError("invalid external high control")
    return "ordinary"


def code(vertices, v, body: Row):
    """Ordinary columns can address any earlier local head below row 3."""
    a = {0: 0}
    special = set()
    out = ()
    for i, c in enumerate(body, v.start):
        f, g, h = c
        op = classify(vertices, v, c)
        if f not in a or h in special:
            raise ValueError("bad low link or third row into a tag")
        if op == "ordinary":
            if g not in a or h not in a:
                raise ValueError("nonlocal ordinary edge")
            a[i] = len(out) + 1
            out += ((a[f], a[g], a[h]),)
        else:
            a[i] = len(out) + 1
            special.add(i)
            t = vertices[g]
            typ = op if op == "J" else status(vertices, v, g)
            out = packet(out, weight(typ, t.layer, t.depth), a[f])
            if op == "J":
                out += ONE
    return out


@dataclass(frozen=True)
class State:
    p: Row
    starts: tuple[int, ...]

    def inspect(self):
        if validate(self.p) != 3 or self.starts[:1] != (1,):
            raise ValueError("missing first three-row root")
        vertices = {}
        last = None
        path = ()
        for j, b in enumerate(self.starts):
            stop = self.starts[j + 1] if j + 1 < len(self.starts) else len(self.p) + 1
            if not b < stop <= len(self.p) + 1:
                raise ValueError("invalid node boundary")
            f, s, h = self.p[b - 1]
            if not ((s == 0 and not h) or s in path):
                raise ValueError("middle edges do not form a preorder")
            path = (path[: path.index(s) + 1] if s else ()) + (b,)
            parent = vertices.get(s)
            if h:
                if s != h or not parent or parent.form != "bare":
                    raise ValueError("an S must be attached to a bare root")
                layer = parent.layer
                d = 0
                start = b + 1
                if b == s + 1:
                    if f != s:
                        raise ValueError("the first S must be K")
                    form = "K"
                else:
                    form = "S"
                    if status(vertices, last, s) != "live":
                        raise ValueError("S after a plain child")
            else:
                layer = 0 if not s else parent.layer + int(parent.is_s)
                d = 0 if not s or parent.is_s else parent.depth + 1
                if stop == b + 1:
                    if stop > len(self.p) or self.p[stop - 1] != (b, b, b):
                        raise ValueError("an unturned root needs K")
                    form = "bare"
                    start = stop
                else:
                    form = "U"
                    start = b + HEAD
                    if start > stop or self.p[b : start - 1] != ((b, b, 0), (b + 1,) * 3):
                        raise ValueError("wrong turned root")
            if form != "K" and f and (last is None or f < last.start):
                raise ValueError("a seam may only use the preceding body")
            v = Vertex(b, start, stop, s, layer, d, path, form)
            vertices[b] = v
            last = v
        return vertices

    def labels(self, vertices=None):
        if vertices is None:
            vertices = self.inspect()
        lab = []
        for v in vertices.values():
            if v.form == "bare":
                lab.append(None)
                continue
            t = self.p[v.start - 1 : v.stop - 1]
            if v.stop in vertices:
                nxt = vertices[v.stop]
                c = self.p[v.stop - 1]
                t += (c,)
                if not nxt.is_s:
                    b = nxt.b
                    t += ((b, b, 0), (b + 1,) * 3)
            lab.append(code(vertices, v, t))
        return lab

    def op(self, vertices=None):
        if vertices is None:
            vertices = self.inspect()
        v = vertices[self.starts[-1]]
        if v.stop == v.start:
            if v.form == "K":
                return "turn"
            if len(vertices) == 1:
                return "base"
            return "pop-S" if v.is_s else "pop-R"
        return classify(vertices, v, self.p[-1])

    def move(self, k: int, op=None):
        if op is None:
            op = self.op()
        if op == "turn":
            return State(turn(self.p), self.starts[:-1])
        if op in ("pop-S", "pop-R"):
            return State(self.p, self.starts[:-1])
        if op == "base":
            raise ValueError("base case")
        starts = self.starts
        if op in ("J", "H"):
            b = self.p[-1][1]
            w = len(self.p) - b
            part = starts[starts.index(b) :]
            starts += tuple(t + j * w for j in range(1, k + 1) for t in part)
        return State(expand(self.p, k), starts)

    def check_move(self, k: int):
        vs = self.inspect()
        op = self.op(vs)
        old = self.labels(vs)
        if op == "base":
            assert self.p == step(ONE)
            return
        q = self.move(k, op)
        ws = q.inspect()
        new = q.labels(ws)
        if op == "turn":
            assert old[-2:] == [None, ()] and new == old[:-2] + [()]
        elif op in ("pop-R", "pop-S"):
            assert new == old[:-1]
        elif op == "ordinary":
            assert new == old[:-1] + [expand(old[-1], k)]
        else:
            b = self.p[-1][1]
            z = vs[b]
            j = self.starts.index(b)
            v = vs[self.starts[-1]]
            if op == "J":
                assert status(vs, v, b) == "live"
                assert all(t.layer > z.layer or t.is_s for t in vs.values() if t.b > b)
            tail = old[j:-1]
            body = code(vs, v, self.p[v.start - 1 : -1])
            assert new[-1] == body and new[:j] == old[:j] and len(body) < len(old[-1])
            assert len(new) == j + (k + 1) * (len(tail) + 1)
            low = old[-1][len(body)][0]
            for i in range(k + 1):
                a = j + i * (len(tail) + 1)
                b1 = ws[q.starts[a]]
                assert new[a : a + len(tail)] == tail
                assert b1.layer == z.layer
                assert b1.depth == z.depth + (i if op == "J" else 0)
                if i == k:
                    break
                newlast = new[a + len(tail)]
                if op == "J":
                    assert newlast == old[-1][:-1]
                else:
                    # The upper code at a proper root uses a larger finite iterate.
                    x = weight(status(vs, v, b), z.layer, z.depth)
                    assert old[-1] == packet(body, x, low)
                    if z.is_s:
                        assert newlast == packet(body, weight("J", z.layer), low) + ONE
                    else:
                        s = z.parent
                        if not s:
                            head = ONE
                        elif vs[s].is_s:
                            head = weight("S", vs[s].layer)
                        else:
                            head = weight("past", vs[s].layer, vs[s].depth)
                        assert newlast == packet(body, step(head), low)
        return q


def actual(r: int, k: int) -> State:
    """The kth term in the rth nonempty pair, after a box and a turn."""
    if r <= 0:
        raise ValueError("at least one pair required")
    q = expand(expand(P, r), k)
    z = turn_at(box2(q, 2 * r, 2 * r), 2 * r)
    return State(z, tuple(range(1, 2 * r)))


def root(i: int):
    """The negative logical names are not physical BMS addresses."""
    return -2 * i - 1


def anchor(i: int):
    return -2 * i - 2


def tag(i: int, p: int = 0):
    return (p, root(i), root(i))


def decode(address: int):
    return (-address - 1) // 2


def prefix(history: tuple[int, ...]):
    """Each entry is the number of U's at an optional extra head, zero if absent."""
    p = ()
    mapping = {}
    for i, n in enumerate(history):
        prev = len(p)
        if n:
            c = prev + 1
            p += ((0, prev, 0),)
            for _ in range(n):
                p = join(p, U, c)
            prev = c
        b = len(p) + 1
        p += ((0, prev, 0), (b, b, b))
        mapping[root(i)] = b
        mapping[anchor(i)] = b + 1
    return p, mapping


def concrete(history: tuple[int, ...], t: Row):
    a, names = prefix(history)
    k = len(a)
    names[0] = 0
    return a + tuple(tuple(names[v] if v <= 0 else v + k for v in c) for c in t)


def program(t: Row, L: int):
    """Lower code. An incoming third-row edge to a special column is forbidden."""
    special = set()
    a = {0: 0}
    out = ()
    for i, c in enumerate(t, 1):
        f, g, h = c
        if (not f and c != tag(L)) or f not in a or h in special:
            raise ValueError("wrong low letter or third-row target")
        start = len(out) + 1
        if g < 0:
            d = decode(g)
            if d > L or (h and (g != root(d) or h != g)):
                raise ValueError("bad tag")
            special.add(i)
            block = weight("J", d) if h or g == anchor(d) else values(d).r
            out = packet(out, block, a[f])
        else:
            if g not in a or h not in a:
                raise ValueError("bad positive address")
            out += ((a[f], a[g], a[h]),)
        a[i] = start
    return out


def logical_expand(t: Row, k: int) -> Row:
    if t[-1][1] < 0:
        raise ValueError("external last control")
    return expand(t, k)


def trunc(q: Row, length: int):
    return compare(q[:length], q, range(1, length + 1))


def fresh(history: tuple[int, ...], t: Row, k: int):
    """Keep the next seam and follow its low parent until the spare J appears."""
    q = concrete(history, t)
    r = expand(q, k)
    last = expand(q, k + 1)
    c = trunc(last, len(r) + 1)
    yield c
    y = c.source
    while y[-1][0]:
        x = r + ((y[-1][0], 0, 0),)
        yield compare(x, y, range(1, len(y) + 1))
        c = trunc(expand(x, 1), len(y))
        yield c
        y = c.source
    assert y == concrete(history, logical_expand(t, k) + (tag(len(history) - 1),))


def expose(history: tuple[int, ...], t: Row):
    """Read P through K, or J by one copy and a top turn."""
    f, g, h = t[-1]
    i = decode(g)
    assert f > 0 and (h or g == anchor(i))
    y = concrete(history, t)
    if not h:
        c = trunc(expand(y, 1), len(y))
        v = t[:-1] + (tag(i, f),)
        assert c.source == concrete(history, v)
    else:
        c = trunc(expand(y, 1), len(y) + 1)
        v = join(t[:-1] + ((f, root(i), 0),), U, len(t))
        assert turn(c.source) == concrete(history, v)
    assert program(t, len(history) - 1) == program(v, len(history) - 1)
    return v, c


def direct(q: Row, keep: list[int]):
    """Drop unused positions. All surviving edges must still have their target."""
    pos = {t: i for i, t in enumerate(keep, 1)}
    pos[0] = 0
    return tuple(tuple(pos[t] for t in q[i - 1]) for i in keep)


def boost(history: tuple[int, ...], t: Row, k: int):
    """Expose k additional copies of U just before the selected active root.

    Return each comparison and test every turn, middle box and prefix identity.
    The last output is the new program with the selected H replaced by its
    lower approximation. The new history can be reused in later steps.
    """
    f, g, h = t[-1]
    i = decode(g)
    L = len(history) - 1
    assert g == root(i) and not h and f > 0 and k > 0
    before, mapping = prefix(history)
    x = concrete(history, t + (tag(L),))
    b = mapping[root(i)]
    goal = concrete(history, t + (tag(i),))
    for _ in range(4 * (L - i)):
        if x == goal:
            break
        c = trunc(expand(x, 1), len(x))
        yield c
        x = c.source
    assert x == goal
    # There are k old pairs at this level. Only the last copy keeps the tail.
    w = len(x) - b
    q = expand(x, k)
    keep = list(range(1, b)) + [b + d * w + j for d in range(k) for j in (0, 1)]
    keep.extend(range(b + k * w, len(q) + 1))
    y = direct(q, keep)
    yield compare(y, q, keep)
    for j in reversed(range(k)):
        # No old K is referred to by the retained suffix.
        b1 = b + 2 * j + 1
        y = turn_at(y, b1)
        assert y
    # Merge all but the last active root, keeping the upper references.
    m = history[i]
    a = b - 1 - 2 * m if m else b
    count = m if m else 1
    while count < m + k:
        end = a + 2 * count
        z = box2(y, a, end)
        assert z
        copy_len = end - a + 1
        keep = list(range(1, a)) + list(range(end + 2, end + 2 + copy_len))
        keep.extend(range(end + 3 + copy_len, len(z) + 1))
        y = direct(z, keep)
        yield compare(y, z, keep)
        count += 1
    newhistory = history[:i] + (m + k,) + history[i + 1 :]
    assert y == concrete(newhistory, t)
    c = trunc(expand(y, 1), len(y))
    yield c
    assert c.source[-1][1:] == (a, 0)
    y = c.source
    c = trunc(expand(y, 1), len(y) + 2 * (m + k))
    yield c
    p = t[:-1] + ((f, anchor(i - 1) if i else 0, 0),)
    for _ in range(m + k):
        p = join(p, U, len(t))
    assert c.source == concrete(newhistory, p)
    old = program(t, L)
    lower = program(p, L)
    seed = weight("J", i - 1) if i else ONE
    assert lower == packet(program(t[:-1], L), power(seed, m + k), old[-len(values(i).r)][0])
    return newhistory, p


def simple(L: int, k: int):
    return (tag(L),) + tuple((i, i, 0) for i in range(1, k + 1))


def primary(r: int, k: int):
    """Obtain the main lower program by dropping the two auxiliary positions."""
    q = box2(expand(expand(P, r), k), 2 * r, 2 * r)
    v = concrete((0,) * r, simple(r - 1, k))
    keep = list(range(1, 2 * r + 1)) + [2 * r + 2] + list(range(2 * r + 4, len(q) + 1))
    return compare(v, q, keep)


def solve(p: Row) -> Row | None:
    """P, all P[r] (r>0), and their forward turns."""
    if len(p) < 3 or p[:2] != P[:2]:
        return None
    n = len(p)
    if n % 2 and p[-1] == (0, n - 1, n - 2):
        if p[:-1] == expand(P, (n - 3) // 2):
            return limit()
        return None
    if n < 4 or p[-1] != (n - 1,) * 3:
        return None
    end = n - 1
    while end >= 4 and p[end - 1] == (end - 1, end - 1, 0):
        end -= 1
    if not end % 2 or end < 3:
        return None
    r = (end - 1) // 2
    if p[:end] != expand(P, r)[:-1]:
        return None
    return values(r - 1).y
