"""Compare arbitrary backwards tables by mapping blocks to earlier copies.

The search is finite. A match certifies <=, and a failed search is inconclusive.
See free-packet-return.zh-CN.md and free-lean/FreeReturnCheck.lean.
"""

from __future__ import annotations
from typing import NamedTuple
from free_bms import Row, control, fmt, parse, validate


class Map(NamedTuple):
    image: tuple[int, ...]
    level: tuple[int, ...]

    def wire(self, p: Row, q: Row):
        return (p, (q, tuple(self)))

    def blocks(self):
        f = self.image
        a = 1
        while a < len(f):
            b = a
            while b + 1 < len(f) and f[b + 1] == f[a]:
                b += 1
            if b > a:
                yield a, b, f[a], self.level[a]
            a = b + 1


def accept(p: Row, q: Row, cert: Map) -> bool:
    """Check the given arrays directly, independently of the search."""
    f, d = cert
    if validate(p) and len(p[0]) != validate(q):
        return False
    if len(f) != len(p) + 1 or len(d) != len(f):
        return False
    if any(type(x) is not int or x < 0 for x in f + d):
        return False
    if f[0] != 0 or f[-1] > len(q) or any(a > b for a, b in zip(f, f[1:])):
        return False
    a = 0
    for i, c in enumerate(p, 1):
        if f[i] > f[i - 1]:
            a = i
            for r, x in enumerate(c, 1):
                if x:
                    if f[x] == f[x - 1] or q[f[i] - 1][r - 1] != f[x]:
                        return False
                    if r > d[x] and f[x] == f[x + 1]:
                        return False
        else:
            if a == 0 or not control(p[a - 1]) < d[a] <= len(c):
                return False
            t = q[f[a] - 1][d[a] - 1]
            if not 0 < t < f[a] - (i - a):
                return False
            y = q[t + (i - a) - 1]
            for u, v in zip(c, y):
                if u and (u < a or v != t + (u - a)):
                    return False
    return True


def intervals(p: Row):
    """All possible head/end pairs and their minimum row, by head."""
    n = len(p)
    out = [[] for _ in range(n + 1)]
    if not p:
        return out
    h = len(p[0])
    used = [[0] * h for _ in range(n + 1)]
    for i, c in enumerate(p, 1):
        for r, x in enumerate(c):
            if x:
                used[x][r] = i
    for a in range(1, n):
        lo = control(p[a - 1]) + 1
        if lo > h:
            continue
        stop = 0
        for b in range(a + 1, n + 1):
            if any(0 < x < a for x in p[b - 1]):
                break
            stop = max(stop, *used[b])
            if stop <= b:
                d = max([lo] + [r for r, i in enumerate(used[a], 1) if i > b])
                out[a].append((b, d))
    return out


def find(p: Row, q: Row, *, require_block=False) -> Map | None:
    """Complete for this comparison. Try longer blocks before singletons."""
    h = validate(p)
    if h and h != validate(q):
        return
    spans = intervals(p)
    f = [0]
    levels = [0] * (len(p) + 1)

    def walk(a, used):
        if a > len(p):
            if used or not require_block:
                return Map(tuple(f), tuple(levels))
            return
        targets = [(r, f[x]) for r, x in enumerate(p[a - 1]) if x]
        for j in range(f[-1] + 1, len(q) + 1):
            if any(q[j - 1][r] != v for r, v in targets):
                continue
            for b, low in reversed(spans[a]):
                for d in range(low, h + 1):
                    t = q[j - 1][d - 1]
                    if not 0 < t < j - (b - a):
                        continue
                    if any(
                        x and y != t + x - a
                        for k in range(1, b - a + 1)
                        for x, y in zip(p[a + k - 1], q[t + k - 1])
                    ):
                        continue
                    f.extend([j] * (b - a + 1))
                    levels[a] = d
                    if ans := walk(b + 1, True):
                        return ans
                    levels[a] = 0
                    del f[a:]
                    # Later choices cannot depend on the specific working row.
                    break
            f.append(j)
            if ans := walk(a + 1, used):
                return ans
            f.pop()

    result = walk(1, False)
    if result:
        assert accept(p, q, result)
    return result


def verified(p: Row, q: Row, cert: Map) -> bool:
    import sys
    import json
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    import build

    (line,) = build.run("ReturnProbe", json.dumps(cert.wire(p, q)) + "\n")
    return json.loads(line)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("source", help="quoted table on the left")
    cli.add_argument("target", help="quoted table on the right")
    cli.add_argument("--block", action="store_true", help="require at least one nonsingleton")
    cli.add_argument("--lean", action="store_true", help="validate the match with the Lean checker")
    args = cli.parse_args()
    a, b = parse(args.source), parse(args.target)
    if not (result := find(a, b, require_block=args.block)):
        print("UNKNOWN")
    else:
        if args.lean and not verified(a, b, result):
            raise RuntimeError("Lean rejected the generated map")
        print(fmt(a), "<=", fmt(b))
        print("image", *result.image[1:])
        for i, j, t, d in result.blocks():
            print("block", i, j, "uses", t, "row", d, "at", b[t - 1][d - 1])
        if args.lean:
            print("Lean accepted")
