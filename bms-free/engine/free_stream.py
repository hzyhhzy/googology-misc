"""Compare all terms by certifying a period and its seam at once."""

from __future__ import annotations

from free_bms import Row, control, parse, fmt, validate
from free_row_le import Constraints, from_possible


def template(p: Row):
    if not p or not (m := control(p[-1])):
        raise ValueError("expected a live final column")
    u = p[-1][m - 1]
    return u, p[:-1] + (p[-1][: m - 1] + p[u - 1][m - 1 :],)


def constraints(a: Row, u: int) -> Constraints:
    loc = [set()] + [{(i, r) for r, t in enumerate(c, 1) if t} for i, c in enumerate(a, 1)]
    # Both a copied head and the initial head have the root's label.
    loc[u].update(loc.pop())
    changed = True
    while changed:
        changed = False
        for tags in loc:
            for i, r in tuple(tags):
                targets = loc[a[i - 1][r - 1]]
                n = len(targets)
                targets.update(x for x in tags if x[1] < r)
                changed |= n != len(targets)
    return from_possible(a, loc)


def reconstruct(q: Row, u: int, *, fill=True):
    """All choices of the control row with the least added assignments."""
    h = len(q[0])
    head = list(q[u - 1])
    for m in range(h, 0, -1):
        x = head[m - 1]
        y = q[-1][m - 1]
        if x != y:
            if not fill or (x and y) or y >= u:
                break
            head[m - 1] = x or y
        yield (q[: u - 1] + (tuple(head),) + q[u:-1] + (q[-1][: m - 1] + (u,) + (0,) * (h - m),))


def alternatives(p: Row, *, fill=True, complete=True):
    if not p or not any(p[-1]):
        return
    u, a = template(p)
    c = constraints(a, u)
    seen = {p}
    for x in c.assignments() if complete else (c.least(),):
        for q in reconstruct(c.build(x), u, fill=fill):
            if q not in seen:
                seen.add(q)
                yield q


def witness(p: Row, q: Row):
    if validate(p) != validate(q) or len(p) != len(q) or not p or not any(p[-1]) or not any(q[-1]):
        return None
    u, a = template(p)
    v, b = template(q)
    if u == v and (d := constraints(a, u).witness(b)):
        return p, (q, d[1][1])
    return None


def verified(p: Row, q: Row):
    import json
    from pathlib import Path
    import sys

    data = witness(p, q)
    if data is None:
        return False
    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    try:
        import build
    finally:
        sys.path.pop(0)
    (row,) = build.run("StreamProbe", json.dumps(data) + "\n")
    return json.loads(row) is True


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("source")
    cli.add_argument("target", nargs="?")
    cli.add_argument("--lean", action="store_true")
    args = cli.parse_args()
    p = parse(args.source)
    validate(p)
    if args.target:
        q = parse(args.target)
        ok = verified(p, q) if args.lean else witness(p, q) is not None
        print(f"{fmt(p)} <= {fmt(q)}" if ok else "UNKNOWN")
    else:
        for q in alternatives(p):
            print(fmt(q))
