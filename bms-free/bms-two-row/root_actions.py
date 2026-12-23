"""A finite grammar of root actions closed under concatenation and repetition."""
from functools import cache
from importlib import import_module

v = import_module("bms-two-row.veblen")
c = v.cnf


def summarize(actions):
    """Largest Veblen grade, total multiplicity at that grade, parameter bound."""
    g = v.maximum(*(grade for grade, _, _ in actions))
    count, floor = (), ()
    for grade, amount, threshold in actions:
        floor = v.maximum(floor, amount, threshold)
        if c.compare(grade, g) == 0:
            count = c.add(count, amount)
    return g, count, floor


def repeat(actions, high, length):
    g, a, d = summarize(actions)
    if high:
        return ((c.add(g, length), c.ONE, d),)
    return ((g, c.times_omega_power(a, length), d if g else ()),)


def solve(row, value, depths):
    """value is called only on strictly shorter graphs. None propagates an open case."""
    if len(row) < 3 or any(not p for p, _ in row[1:]):
        return None

    @cache
    def body(start, end, parent, high):
        # All edges leaving the body have the same label. A high external
        # root cannot be used as an internal second-row target.
        result = []
        for p, q in row[start-1:end]:
            if p < start:
                if p != parent or q != high:
                    return None
                result.append((0, 0))
            else:
                if q and (q < start or high and row[q-1][0] < start):
                    return None
                result.append((p-start+1, q-start+1 if q else 0))
        return value(tuple(result))

    @cache
    def parse(start, end):
        p, q = row[start-1]
        if p != 1:
            return None
        weight = body(start, end, 1, q)
        if weight is not None:
            return ((c.ONE if q else (), weight, ()),)
        for cut in range(end, start, -1):
            p, q = row[cut-1]
            if p == 1:
                tail = parse(cut, end)
                if tail is not None:
                    head = parse(start, cut-1)
                    if head is not None:
                        return head + tail
            elif p == start and q in (0, 1):
                length = body(cut, end, start, q)
                if length is not None:
                    head = parse(start, cut-1)
                    if head is not None:
                        return repeat(head, bool(q), length)
        return None

    for start in range(2, len(row)+1):
        actions = parse(start, len(row))
        if actions is None:
            continue
        prefix = value(row[:start-1])
        if prefix is None:
            continue
        principal, = prefix
        s = prefix if isinstance(principal, c.Epsilon) else principal
        for grade, amount, lower in actions:
            s = v.jumps(grade, amount, v.maximum(s, lower), depths)
        return c.write_standard(c.omega_power(s))
    return None
