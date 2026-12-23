"""A uniform bound on simultaneous f/g paths over all three-row descendants.

This is a structural certificate. It does not bound the actual expansion rank.
"""

from __future__ import annotations

from free_bms import Row, expand, parse, validate


def heights(p: Row) -> tuple[int, ...] | None:
    """Least pointwise depth vector satisfying Free.Fork.Cert, or None."""
    if p and validate(p) != 3:
        raise ValueError("expected a three-row table")
    home = [0]
    d = [0]
    for i, (f, g, h) in enumerate(p, 1):
        if home[h] != h or (h and g and home[g] != h):
            return None
        if f and (home[f] == f or home[f] < max(h, home[g])):
            return None
        home.append(h or i)
        d.append(1 + d[g] if home[g] < g else 0)
    return tuple(d)


def longest(p: Row) -> tuple[int, ...]:
    """A longest simultaneous chain of positive vertices in rows 1 and 2."""
    if p and validate(p) != 3:
        raise ValueError("expected a three-row table")
    F = [set()]
    G = [set()]
    best = [()]
    for i, (f, g, _) in enumerate(p, 1):
        F.append(F[f] | {f})
        G.append(G[g] | {g})
        best.append(max((best[t] for t in F[i] & G[i]), key=len) + (i,))
    return max(best, key=len)


SEED = parse("000 011 222")


def term(k: int) -> Row:
    return expand(SEED, k)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("columns", nargs="+")
    args = cli.parse_args()
    p = parse(" ".join(args.columns))
    validate(p)
    d = heights(p)
    print("longest chain here", *longest(p))
    print("width bound over descendants", max(d) + 1 if d else "UNKNOWN")
