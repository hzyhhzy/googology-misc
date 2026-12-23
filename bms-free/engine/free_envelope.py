"""Canonical marked endpoints for simultaneous row-ancestor embeddings."""

from __future__ import annotations

from free_bms import Row, validate
from free_bounds import closure as ceiling


def floor(p: Row) -> Row:
    """Greatest marked table embedding in p, using cumulative intersections.

    Bit j records the positive *strict* ancestor j of a column. Each row
    is computed on the original p. The largest common ancestor supplies
    the parent of the intersection forest, with zero for the empty set.
    """
    h = validate(p)
    a = [[] for _ in p]
    keep = [-1] * (len(p) + 1)
    for r in range(h):
        reach = [0]
        for i, c in enumerate(p, 1):
            j = c[r]
            reach.append((reach[j] | (1 << (j - 1))) if j else 0)
            keep[i] &= reach[i]
            a[i - 1].append(keep[i].bit_length())
    return tuple(map(tuple, a))


def normalize(p: Row) -> Row | None:
    """Return the common marked normal form, or None if the bounds differ."""
    from free_solver import marked_nf

    x = marked_nf(floor(p))
    return x if x == marked_nf(ceiling(p)) else None


def verified(p: Row) -> tuple[Row, Row, Row | None]:
    """Have Lean construct both bounds and compute the common form, if any."""
    import json
    from pathlib import Path
    import sys

    validate(p)
    sys.path.insert(0, str(Path(__file__).with_name("free-lean")))
    import build

    (raw,) = build.run("EnvelopeProbe", json.dumps(p) + "\n")
    a, (c, v) = json.loads(raw)
    return tuple(map(tuple, a)), tuple(map(tuple, c)), None if v is None else tuple(map(tuple, v))


if __name__ == "__main__":
    import argparse
    from free_bms import fmt, parse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    cli.add_argument("--lean", action="store_true", help="compute the result in Lean")
    args = cli.parse_args()
    q = parse(" ".join(args.columns))
    if args.lean:
        x, y, ans = verified(q)
    else:
        x, y, ans = floor(q), ceiling(q), normalize(q)
    print("floor", fmt(x))
    print("ceiling", fmt(y))
    print("answer", fmt(ans) if ans is not None else "unknown")
