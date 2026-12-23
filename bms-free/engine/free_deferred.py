"""A low edge may be supplied at a later higher-row cut, in any height.

See free-deferred.zh-CN.md. All column numbers are one-based. The
source of the comparison is marked. The target need not be.
"""

from __future__ import annotations
from typing import NamedTuple
from free_bms import Row, control, marked, parse, fmt, validate
from free_bounds import ancestor, closure


def reaches(p: Row, q: int, a: int, z: int) -> bool:
    """Starting at q, use any low edge from [q,z) to descend, stopping at a."""
    if q < a:
        return False
    if q == a:
        return True
    end = a
    for i in range(a + 1, z):
        if a <= p[i - 1][0] <= end:
            if q <= i:
                return True
            end = i
    return False


def last_cuts(s: Row) -> list[int]:
    """Last descendant via highest live controls, excluding row-one cuts."""
    end = list(range(len(s) + 1))
    for i in range(len(s), 0, -1):
        m = control(s[i - 1])
        if m >= 2:
            j = s[i - 1][m - 1]
            end[j] = max(end[j], end[i])
    return end


class Delay(NamedTuple):
    i: int
    last: int


def witness(s: Row, p: Row, f: tuple[int, ...] | None = None) -> tuple[Delay, ...] | None:
    """A non-None result proves rank(s) <= rank(p). Include 0 in a custom f."""
    if f is None:
        f = tuple(range(len(s) + 1))
    if len(f) != len(s) + 1 or f[0] or f[-1] > len(p) or any(x >= y for x, y in zip(f, f[1:])):
        return None
    if not s:
        return ()
    if len(s[0]) != len(p[0]) or not marked(s):
        return None
    end = last_cuts(s)
    out = []
    for i, c in enumerate(s, 1):
        x = f[i]
        if any(v and not ancestor(p, x, r, f[v]) for r, v in enumerate(c[1:], 1)):
            return None
        a = f[c[0]]
        if not a or reaches(p, p[x - 1][0], a, x):
            continue
        j = end[i]
        if j <= i or not reaches(p, x, a, f[j] + 1):
            return None
        out.append(Delay(i, j))
    return tuple(out)


def solve(p: Row) -> Row | None:
    """Return a marked table of the same rank, before marked normalization."""
    if not p or len(p[0]) < 2:
        return None
    c = closure(p)
    if witness(c, p) is not None:
        return c


def verified(p: Row, s: Row | None = None, f: tuple[int, ...] | None = None):
    """Ask Lean to decide equality to the ceiling and normalize when certified."""
    import json
    import sys
    from pathlib import Path

    validate(p)
    payload = p
    if s is not None:
        validate(s)
        if f is None:
            f = tuple(range(len(s) + 1))
        payload = s, (p, (f, True))
    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    try:
        import build
    finally:
        sys.path.pop(0)
    (line,) = build.run("DeferredProbe", json.dumps(payload) + "\n")
    raw = json.loads(line)
    if s is not None:
        good, raw = raw
        assert good == (witness(s, p, f) is not None)
    return None if raw is None else tuple(map(tuple, raw))


if __name__ == "__main__":
    import argparse
    from free_solver import marked_nf

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--source", help="try a given marked source instead of the ceiling")
    cli.add_argument("--image", help="comma separated positive columns, omitting zero")
    cli.add_argument("--lean", action="store_true", help="verify and normalize in Lean")
    opts = cli.parse_args()
    p = parse(" ".join(opts.columns))
    validate(p)
    s = parse(opts.source) if opts.source else closure(p)
    validate(s)
    f = (0, *map(int, opts.image.split(","))) if opts.image else None
    if opts.lean:
        result = verified(p, s, f) if opts.source or f is not None else verified(p)
        print("unknown" if result is None else fmt(result))
        raise SystemExit
    cert = witness(s, p, f)
    print("source", fmt(s))
    if cert is None:
        print("unknown")
    else:
        print("delays", cert)
        print("answer" if not opts.source else "lower", fmt(marked_nf(s)))
