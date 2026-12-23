"""Compose coloured single-address blocks by low and diagonal high edges."""
from importlib import import_module

single = import_module("bms-two-row.one_address")
gates = import_module("bms-two-row.colored_gate")
w, c, one = single.w, single.c, single.one


def partition(row):
    """Find a finest admissible partition by polynomial interval tests."""
    n = len(row)
    if any(q and row[q-1][1] for _, q in row):
        return None
    # An edge from outside a block may land at its first column only.
    entering = [0]*(n + 1)
    for i, pair in enumerate(row, 1):
        for j in pair:
            if j:
                for stop in range(j, i):
                    entering[stop] = max(entering[stop], j)
    best = [-1]*(n+1)
    before = [0]*(n+1)
    best[0] = 0
    for a in range(1, n+1):
        if best[a-1] < 0:
            continue
        inner = 0
        for b in range(a, n+1):
            p, q = row[b-1]
            if q >= a:
                if inner and inner != q:
                    break
                inner = q
            elif q and p != q:
                break
            if entering[b] > a:
                continue
            if best[b] < best[a-1]+1:
                best[b] = best[a-1]+1
                before[b] = a
    if best[n] < 0:
        return None
    blocks = []
    while n:
        a = before[n]
        blocks.append((a, n))
        n = a-1
    return tuple(reversed(blocks))


def _letter(p, q):
    # Negative codes leave positive local addresses and all scratch colours free.
    return -10 - 2*p - bool(q)


def evaluate(row, blocks, arithmetic):
    # Each block head has a private colour until all incoming edges are read.
    suffix = None
    for a, b in reversed(blocks):
        local = [(gates.HEAD, 0)]
        for p, q in row[a:b]:
            if p < a:
                local.append((_letter(p, q), 0))
            else:
                local.append((p-a+1, q-a+1 if q else 0))
        body = single.coloured_word(tuple(local), arithmetic[-1])
        low, high = _letter(a, 0), _letter(a, a)
        if high in one.counts(suffix):
            body = gates.read(suffix, body, low, high, *arithmetic)
        else:
            body = w.join(body, suffix)
            if low in one.counts(suffix):
                body = w.scan(body, low)
        suffix = gates.rename(body, gates.HEAD, _letter(*row[a-1]))
    assert one.counts(suffix).keys() <= {_letter(0, 0)}
    return c.write_standard(one.counts(suffix).get(_letter(0, 0), ()))


def solve(row, arithmetic):
    blocks = partition(row)
    return None if blocks is None else evaluate(row, blocks, arithmetic)
