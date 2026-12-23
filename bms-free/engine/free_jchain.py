"""Chains of middle parents sharing a third parent.

The lower comparison in free-jchain.zh-CN.md allows a different subsequence
of the earlier blocks for each occurrence. Labels are proof annotations.
No label changes the physical table or the expansion rule.
"""

from __future__ import annotations

from functools import lru_cache
from typing import NamedTuple
from free_bms import Column, Row, control, expand, move, parse, turn, validate
from free_jpacket import ONE, U, box2, compare, join, normal, packet, step, turn_at
from free_jlayers import power, trunc

C = parse("000 111 022")
Seed = tuple[int, ...]
History = tuple[tuple[int, int], ...]


def w(a: Row, n: int) -> Row:
    """Iterate the operation of the previous level a positive finite number of times, then take the supremum."""
    return step(a) + ((len(a) + 1, 0, 0),) * n


def x(a: Row, j: int) -> Row:
    return step(w(a, 1)) if not j else w(a, j + 1)


@lru_cache(1)
def bound() -> Row:
    return normal(w(ONE, 1) + ((len(ONE) + len(U) + 1, 0, 0),))


def seed_value(hist: History, seed: Seed) -> Row:
    a = ONE
    for b in seed:
        a = x(a, hist[b][0])
    return a


class Tag(NamedTuple):
    f: int
    kind: str
    i: int
    j: int = 0
    seed: Seed = ()
    via: int | None = None

    def weight(self, hist: History) -> Row:
        f, kind, i, j, seed, via = self
        if not 0 <= i < len(hist) or not 0 <= j <= hist[i][0]:
            raise ValueError("no such position")
        if via is not None and (kind != "P" or not -1 <= via < i):
            raise ValueError("invalid earlier block")
        b = i if via is None else via
        if any(u >= v for u, v in zip((-1,) + seed, seed + (max(b, 0),))):
            raise ValueError("the seed must use a strict subsequence before the chosen block")
        a = seed_value(hist, seed)
        if kind == "H" and not j:
            return w(a, 1)
        if kind == "P" and via is not None:
            return x(a, hist[b][0]) if b >= 0 else ONE
        if kind in ("J", "P"):
            return x(a, j)
        raise ValueError("bad tag")

    def physical(self, roots: tuple[int, ...], length: int) -> Column:
        b = roots[self.i]
        f = self.f + length if self.f else 0
        if self.kind == "H":
            return (f, b, 0)
        if self.kind == "P":
            return (f, b + 1 + self.j, 0)
        if self.kind == "J":
            return (f, b + self.j, b)
        raise ValueError(self.kind)

    def shifted(self, i: int, k: int):
        def sh(u):
            return u + k if u >= i else u

        return self._replace(
            i=sh(self.i),
            seed=tuple(map(sh, self.seed)),
            via=sh(self.via) if self.via is not None else None,
        )


Body = tuple[Tag | Column, ...]


def block(t: int, b: int, prev: int) -> Row:
    return ((0, prev, 0), (b, b, b)) + tuple((0, b + j, b) for j in range(1, t + 1))


def prefix(hist: History):
    if not hist or hist[-1][0] != 0:
        raise ValueError("the final block ends in K")
    p = ()
    roots = []
    for t, m in hist:
        if min(t, m) < 0:
            raise ValueError("nonnegative block parameters required")
        prev = len(p)
        if m:
            v = prev + 1
            p += ((0, prev, 0),)
            for _ in range(m):
                p = join(p, U, v)
            prev = v
        b = len(p) + 1
        roots.append(b)
        p += block(t, b, prev)
    return p, tuple(roots)


def concrete(hist: History, t: Body) -> Row:
    p, roots = prefix(hist)
    n = len(p)
    return p + tuple(c.physical(roots, n) if isinstance(c, Tag) else move(c, 1, n) for c in t)


def program(hist: History, t: Body) -> Row:
    q = ()
    a = {0: 0}
    special = set()
    spare = None
    for j, c in enumerate(t, 1):
        f = c[0]
        head = len(q) + 1
        if f not in a:
            raise ValueError("invalid internal low parent")
        if not f:
            if (
                not isinstance(c, Tag)
                or c.kind != "J"
                or c.i != len(hist) - 1
                or c.j != 0
                or spare not in (None, c)
            ):
                raise ValueError("all zero letters must use the same final J")
            spare = c
        if isinstance(c, Tag):
            special.add(j)
            q = packet(q, c.weight(hist), a[f])
        else:
            _, g, h = c
            if g not in a or h not in a or h in special:
                raise ValueError("invalid ordinary control")
            q += ((a[f], a[g], a[h]),)
        a[j] = head
    validate(q)
    return q


def ordinary(t: Body, k: int):
    if isinstance(t[-1], Tag):
        raise ValueError("external end")
    c = t[-1]
    m = control(c)
    u = c[m - 1]
    width = len(t) - u
    result = t[:-1]
    for r in range(k):
        a = t[u - 1]
        if isinstance(a, Tag):
            assert m <= 2
            if m == 2:
                a = a._replace(f=move(c[:1], u, r * width)[0])
        else:
            a = move(c[: m - 1], u, r * width) + a[m - 1 :]
        result += (a,)
        for z in t[u:-1]:
            shift = (r + 1) * width
            if isinstance(z, Tag):
                z = z._replace(f=move((z.f,), u, shift)[0])
            else:
                z = move(z, u, shift)
            result += (z,)
    return result


def fresh(hist: History, t: Body, k: int):
    """Keep one extra seam, then descend by low addresses."""
    u = ordinary(t, k)
    code = program(hist, t)
    assert expand(code, k) == program(hist, u)
    p = concrete(hist, t)
    q = expand(p, k)
    assert q == concrete(hist, u)
    c = trunc(expand(p, k + 1), len(q) + 1)
    yield c
    y = c.source
    while y[-1][0]:
        z = q + ((y[-1][0], 0, 0),)
        yield compare(z, y, range(1, len(y) + 1))
        c = trunc(expand(z, 1), len(z))
        yield c
        y = c.source
    assert y == concrete(hist, u + (t[0],))
    return hist, u + (t[0],)


def to_column(p: Row, wanted: Column):
    """Repeatedly read the next seam in place, preserving the low address."""
    while p[-1] != wanted:
        assert p[-1][1] or p[-1][2]
        c = trunc(expand(p, 1), len(p))
        yield c
        assert c.source[-1][0] == p[-1][0] and c.source[-1][1:] < p[-1][1:]
        p = c.source
    return p


def read_p(hist: History, t: Body):
    a = t[-1]
    assert isinstance(a, Tag) and a.kind == "P" and a.f
    if a.via is None:
        c = a._replace(kind="J")
    elif a.via == -1:
        c = (a.f, 0, 0)
    else:
        c = Tag(a.f, "J", a.via, hist[a.via][0], a.seed)
    u = t[:-1] + (c,)
    q = concrete(hist, u)
    y = yield from to_column(concrete(hist, t), q[-1])
    assert y == q and program(hist, t) == program(hist, u)
    return hist, u


def append_u(t: Body, m: int = 1):
    b = len(t)
    for _ in range(m):
        t += ((b, b, 0), (len(t) + 1,) * 3)
    return t


def expose_j(hist: History, t: Body, k: int):
    """Insert k earlier blocks, leave every earlier chosen seed unchanged."""
    a = t[-1]
    assert isinstance(a, Tag) and a.kind == "J" and a.f and k >= 0
    p = concrete(hist, t)
    i, j = a.i, a.j
    b = prefix(hist)[1][i]
    if not j:
        c = trunc(expand(p, 1), len(p) + 1)
        yield c
        u = append_u(t[:-1] + (a._replace(kind="H"),))
        assert turn(c.source) == concrete(hist, u)
        assert program(hist, t) == program(hist, u)
        return hist, u
    # The incoming g at each seam names c_(j-1) of the preceding block.
    width = len(p) - b
    q = expand(p, k + 1)
    keep = list(range(1, b))
    for r in range(k):
        keep.extend(range(b + r * width, b + r * width + j + 1))
    keep.extend(range(b + k * width, b + (k + 1) * width + 2))
    ht, m = hist[i]
    new = hist[:i] + ((j - 1, 0),) * k + ((ht, 0),) + hist[i + 1 :]
    new = new[:i] + ((new[i][0], m),) + new[i + 1 :]
    prefix_t = tuple(z.shifted(i, k) if isinstance(z, Tag) else z for z in t[:-1])
    seed = a.seed + tuple(range(i, i + k))
    u = prefix_t + (Tag(a.f, "P", i + k, j - 1, seed),)
    y = concrete(new, u)
    y += ((len(y),) * 3,)
    yield compare(y, q, keep)
    u = append_u(u)
    assert turn(y) == concrete(new, u)
    assert program(hist, t[:-1]) == program(new, prefix_t)
    z = seed_value(hist, a.seed)
    for _ in range(k + 1):
        z = x(z, j - 1)
    assert program(new, u) == packet(
        program(hist, t[:-1]), step(z), program(hist, t)[-len(a.weight(hist))][0]
    )
    return new, u


def boost(hist: History, t: Body, k: int):
    """Increase one block's inactive U prefix and read an arbitrary old seed."""
    z = t[-1]
    assert isinstance(z, Tag) and z.kind == "H" and z.f and k > 0
    i = z.i
    b = prefix(hist)[1][i]
    p = concrete(hist, t + (t[0],))
    p = yield from to_column(p, (0, b, b))
    width = len(p) - b
    q = expand(p, k)
    keep = list(range(1, b)) + [b + d * width + j for d in range(k) for j in (0, 1)]
    keep.extend(range(b + k * width, len(q) + 1))
    ht, m = hist[i]
    new = hist[:i] + ((ht, m + k),) + hist[i + 1 :]
    y = concrete(new, t)
    # Temporarily put the unturned K's back before the final full block.
    from free_jlayers import direct

    v = direct(q, keep)
    yield compare(v, q, keep)
    for j in reversed(range(k)):
        v = turn_at(v, b + 2 * j + 1)
        assert v
    a = b - 1 - 2 * m if m else b
    count = m if m else 1
    while count < m + k:
        end = a + 2 * count
        added = box2(v, a, end)
        assert added
        size = end - a + 1
        keep = (
            list(range(1, a))
            + list(range(end + 2, end + 2 + size))
            + list(range(end + 3 + size, len(added) + 1))
        )
        v = direct(added, keep)
        yield compare(v, added, keep)
        count += 1
    assert v == y
    c = trunc(expand(y, 1), len(y))
    yield c
    assert c.source[-1][1:] == (a, 0)
    c = trunc(expand(c.source, 1), len(y) + 2 * (m + k))
    yield c
    if i:
        last = z.seed[-1] if z.seed else -1
        via = None if last == i - 1 else last
        op = Tag(z.f, "P", i - 1, hist[i - 1][0], z.seed[:-1], via)
    else:
        op = (z.f, 0, 0)
    u = append_u(t[:-1] + (op,), m + k)
    assert concrete(new, u) == c.source
    s = seed_value(hist, z.seed)
    v = program(hist, t)
    assert program(new, u) == packet(
        program(hist, t[:-1]), power(s, m + k), v[-len(z.weight(hist))][0]
    )
    return new, u


def main_history(n: int, k: int) -> History:
    if n < 1 or k < 0:
        raise ValueError("nonempty chain and nonnegative copy number required")
    return ((n - 1, 0),) * k + ((0, 0),)


def main_body(k: int, m: int) -> Body:
    return (Tag(0, "J", k, 0, tuple(range(k))),) + tuple((j, j, 0) for j in range(1, m + 1))


def primary(n: int, k: int, m: int):
    """Cut D_n at k, truncate the last block at c_1 and read its first term."""
    if n < 2 or min(k, m) < 0:
        raise ValueError("requires n>=2")
    hist = main_history(n, k)
    y = expand(expand(C, n), k)
    short = prefix(hist)[0]
    b = len(short) - 1
    c = trunc(y, b + 2)
    yield c
    assert c.source == short + ((0, b + 1, b),)
    q = box2(expand(expand(c.source, 1), m), b + 1, b + 1)
    assert q
    u = main_body(k, m)
    keep = list(range(1, b + 2)) + [b + 3] + list(range(b + 5, len(q) + 1))
    yield compare(concrete(hist, u), q, keep)
    s = seed_value(hist, tuple(range(k)))
    assert program(hist, u) == join(x(s, 0), tuple((j, j, 0) for j in range(1, m + 1)))
    return hist, u
