"""Forest comparison for a repeated three-row root.

See free-jstack.zh-CN.md. Addresses here are physical and start at 1.
Each root is followed by U and a local body. The body does not include
the next root. A pending root and its U are charged to the preceding body.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

from free_bms import Row, expand, fmt, parse, validate
from free_jpacket import B, H, J, O, ONE, U, bound, compare, join, normal, packet, step
from free_triple import box2, turn_at

HEAD = 1 + len(U)


@lru_cache(1)
def answer() -> Row:
    return normal(step(bound()[1]))


@lru_cache(128)
def orbit(i: int) -> Row:
    a = ONE
    for _ in range(i):
        a = step(a)
    return a


def kind(c, anc):
    f, g, h = c
    if g and g in anc:
        if h == g == anc[-1]:
            return "J"
        if not h:
            return "H"
        raise ValueError("unpaired external address")
    return "ordinary"


def rewrite(t: Row, anc: tuple[int, ...], pos: int, upper: bool = True) -> Row:
    """Translate one body beginning at pos. anc runs from the tree root to self."""
    r = bound()[0]
    z = step(r)
    a = {0: 0}
    special = set()
    out = ()
    for i, c in enumerate(t, pos):
        f, g, h = c
        typ = kind(c, anc)
        if f not in a or h in special:
            raise ValueError("external low link or top link into a special column")
        if typ == "ordinary":
            if g not in a or h not in a:
                raise ValueError("nonlocal edge in ordinary column")
            out += ((a[f], a[g], a[h]),)
            a[i] = len(out)
        else:
            special.add(i)
            a[i] = len(out) + 1
            if typ == "J":
                out = packet(out, z, a[f])
                if upper:
                    out += ONE
            else:
                q = r if g == anc[-1] else orbit(2 * anc.index(g) + 2)
                out = packet(out, q, a[f])
    return out


@dataclass(frozen=True)
class Stack:
    p: Row
    roots: tuple[int, ...] = (1,)

    def paths(self):
        paths = []
        trail = ()
        start = 1
        for i, b in enumerate(self.roots):
            if b < start or b + HEAD - 1 > len(self.p):
                raise ValueError("overlap or missing head")
            f, s, h = self.p[b - 1]
            if h or (f and f < start) or (s and s not in trail):
                raise ValueError("invalid frame attachment")
            if self.p[b : b + HEAD - 1] != tuple(
                tuple(v + b - 1 if v else 0 for v in c) for c in U
            ):
                raise ValueError("wrong root program")
            trail = (trail[: trail.index(s) + 1] if s else ()) + (b,)
            paths.append(trail)
            start = b + HEAD
        return paths

    def labels(self) -> list[Row]:
        if validate(self.p) != 3 or not self.roots or self.roots[0] != 1:
            raise ValueError("not a rooted three-row table")
        paths = self.paths()
        labels = []
        for i, b in enumerate(self.roots):
            start = b + HEAD
            end = self.roots[i + 1] if i + 1 < len(self.roots) else len(self.p) + 1
            t = self.p[start - 1 : end - 1]
            # Reserve the next head, exactly as it will look after a pop.
            if i + 1 < len(self.roots):
                t += self.p[end - 1 : end - 1 + HEAD]
            labels.append(rewrite(t, paths[i], start))
        return labels

    def op(self):
        if self.roots[-1] + HEAD > len(self.p):
            return "pop" if len(self.roots) > 1 else "base"
        return kind(self.p[-1], self.paths()[-1])

    def move(self, k: int):
        op = self.op()
        if op == "base":
            raise ValueError("end of the decomposition")
        roots = self.roots
        if op == "pop":
            return Stack(self.p, roots[:-1])
        if op in ("J", "H"):
            b = self.p[-1][1]
            w = len(self.p) - b
            piece = roots[roots.index(b) :]
            roots += tuple(u + j * w for j in range(1, k + 1) for u in piece)
        return Stack(expand(self.p, k), roots)

    def check_move(self, k: int):
        """Check the strict drop by comparing physical codes, without evaluating ordinals."""
        lab = self.labels()
        a = self.op()
        if a == "base":
            assert self.p == step(ONE)
            return None
        q = self.move(k)
        new = q.labels()
        if a == "pop":
            assert new == lab[:-1]
        elif a == "ordinary":
            assert new == lab[:-1] + [expand(lab[-1], k)]
        else:
            b = self.p[-1][1]
            j = self.roots.index(b)
            suffix = lab[j:-1]
            first = len(lab) - 1
            assert new[:first] == lab[:first]
            assert len(new) == first + k * (1 + len(suffix)) + 1
            body = rewrite(
                self.p[self.roots[-1] + HEAD - 1 : -1], self.paths()[-1], self.roots[-1] + HEAD
            )
            assert new[-1] == body
            for i in range(k + 1):
                u = first + (1 + len(suffix)) * i
                if i == k:
                    assert new[u] == body and len(body) < len(lab[-1])
                if i < k:
                    assert new[u + 1 : u + 1 + len(suffix)] == suffix
                    if a == "J":
                        assert new[u] == lab[-1][:-1]
                    else:
                        depth = len(self.paths()[j]) - 1
                        p = lab[-1][len(body)][0]
                        old = bound()[0] if j == len(lab) - 1 else orbit(2 * depth + 2)
                        assert lab[-1] == packet(body, old, p)
                        assert new[u] == packet(body, orbit(2 * depth + 1), p)
        return q


def main_term(k: int) -> Stack:
    """B[k] after the middle interval rule and one top turn."""
    q = turn_at(box2(expand(B, k), 2, 2), 2)
    return Stack(q)


def local(t: Row, *, strict=True) -> Row:
    """Check a local program using address 1 as an external dummy."""
    if validate(ONE + t) != 3:
        raise ValueError("height must be 3")
    if strict and (not t or any(not c[0] and c != J for c in t)):
        raise ValueError("every zero low cell must belong to a J")
    return rewrite(t, (1,), 2, False)


def realize(t: Row, n: int | None) -> Row:
    """C for n=None, D_n otherwise."""
    a = step(ONE) if n is None else orbit(n)
    if n is not None:
        return join(join(a + (H,), U, len(a) + 1), t, len(a) + 1)
    return join(a, t)


def prefix_proof(q: Row, p: Row):
    return compare(q, p, range(1, len(q) + 1))


def replenish(t: Row, n: int | None, k: int):
    """Expose J after the kth term by keeping one seam from term k+1."""
    assert t[-1][1] != 1 and t[-1][0] > 1
    e = realize(t, n)
    term = expand(e, k)
    z = expand(e, k + 1)
    u = z[: len(term) + 1]
    yield prefix_proof(u, z)
    while u[-1][0]:
        low = term + ((u[-1][0], 0, 0),)
        yield prefix_proof(low, u)
        z = expand(low, 1)
        u = z[: len(low)]
        yield prefix_proof(u, z)
    assert u == realize(expand(ONE + t, k)[1:] + (J,), n)


def replace_j(t: Row, n: int | None):
    """Expose H U in place of the last J at constant translated rank."""
    assert t[-1][0] > 1 and t[-1][1:] == (1, 1)
    y = join(ONE + t[:-1] + ((t[-1][0], 1, 0),), U, len(t) + 1)[1:]
    assert local(y) == local(t)
    return y, prefix_proof(realize(y, n), expand(realize(t, n), 1))


def increase(t: Row, n: int | None, m: int):
    """Raise the prefix using a spare J, then read the last H at that prefix."""
    assert t[-1][0] > 1 and t[-1][1:] == (1, 0)
    i = 1 if n is None else n
    a = orbit(i)
    p = expand(realize(t + (J,), n), m + int(n is None))
    y = a
    root = 1
    for _ in range(m + 1):
        nxt = len(y) + 1
        y = join(y + ((0, root, 0),), U, nxt)
        root = nxt
    y = join(y, t, root)
    offset = len(a) + (len(t) if n is None else 0)
    select = list(range(1, len(a) + 1))
    for j in range(m + 1):
        z = offset + j * (HEAD + len(t))
        select.extend(range(z + 1, z + 1 + HEAD))
    select.extend(range(z + 1 + HEAD, len(p) + 1))
    yield compare(y, p, select)
    for _ in range(m):
        d = len(a)
        v = a + tuple(
            tuple(1 if u == d + 1 else u - 1 if u > d + 1 else u for u in c) for c in y[d + 1 :]
        )
        yield compare(v, y, [d + 1] * d + list(range(d + 2, len(y) + 1)), 2)
        y = v
        a = step(a)
    assert y == realize(t, i + m)
    z = expand(y, 1)
    c = z[: len(y)]
    yield prefix_proof(c, z)
    t1 = packet(ONE + t[:-1], a, t[-1][0])[1:]
    assert local(t1) == packet(local(t[:-1]), a, local(t)[-len(bound()[0])][0])
    yield compare(realize(t1, i + m), c, list(range(1, len(y))) + [len(y)] * len(a), 2)


def bodies(p: Row):
    """Recognize O K or O U, with optional middle edges back to K.

    One turn of a terminal top control can remove a last incoming edge
    into a middle source. We only use a turn with a zero top target.
    """
    from free_bms import turn
    from free_triple import K

    if len(p) < 4 or len(p[0]) != 3:
        return
    if p[:2] == (O, K):
        width = 2
    elif p[:HEAD] == step(ONE):
        width = HEAD
    else:
        return
    candidates = [p]
    h = p[-1][2]
    if h > width and not p[h - 1][2]:
        candidates.append(turn(p))
    for q in candidates:
        if q[-1][1] in (1, 2) or q[-1][2] in (1, 2):
            continue
        if width == 2 and any(g == 2 for f, g, h in q[2:]):
            boxed = box2(q, 2, 2)
            if not boxed:
                continue
            q = turn_at(boxed, 2)
            if q is None:
                continue
            # d is at HEAD+1 and only the inserted controls refer to it.
            keep = [i for i in range(HEAD + 2, len(q) + 1) if q[i - 1] != (HEAD + 1, 0, 0)]
        else:
            if any(1 < v <= width for col in q[width:] for v in col):
                continue
            keep = list(range(width + 1, len(q) + 1))
        prev = {0: 0, 1: 1, **{b: j for j, b in enumerate(keep, 2)}}
        if not keep:
            continue
        t = tuple(tuple(prev[v] for v in q[b - 1]) for b in keep)
        if t[-1][1] == 1:
            continue
        try:
            inner = local(t)
        except ValueError:
            continue
        yield t, inner


def solve(p: Row):
    """Return a proved equality when the translated program reaches a fixed point."""
    from free_bms import marked
    from free_epsilon import iterate

    for _, inner in bodies(p):
        if not marked(inner):
            continue
        z = bound()[1]
        v = normal(inner)
        if v > z and iterate(z, v) == v:
            return v


if __name__ == "__main__":
    import sys

    p = parse(" ".join(sys.argv[1:])) if len(sys.argv) > 1 else B
    validate(p)
    v = solve(p)
    print(fmt(v) if v else "UNKNOWN")
