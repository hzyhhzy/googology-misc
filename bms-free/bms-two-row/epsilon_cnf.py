"""Ordinary Cantor arithmetic with standard two-row epsilon numbers as atoms."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Epsilon:
    row: tuple
    order: tuple  # Numeric BM4 columns of this standard epsilon seed.


ZERO = ()
ONE = ((),)


def compare(left: tuple, right: tuple) -> int:
    """Compare sums. A monomial is an exponent tuple or an epsilon atom."""
    pending = [(left, right, 0)]
    while pending:
        a, b, index = pending.pop()
        if a is b:
            continue
        stop = min(len(a), len(b))
        while index < stop and a[index] is b[index]:
            index += 1
        if index == stop:
            if len(a) != len(b):
                return 1 if len(a) > len(b) else -1
            continue
        p, q = a[index], b[index]
        pending.append((a, b, index + 1))
        if isinstance(p, Epsilon) and isinstance(q, Epsilon):
            if p.order != q.order:
                return 1 if p.order > q.order else -1
        else:
            # epsilon = omega^epsilon; the ordinary exponent strictly shrinks.
            pending.append(((p,) if isinstance(p, Epsilon) else p,
                            (q,) if isinstance(q, Epsilon) else q, 0))
    return 0


def add(left: tuple, right: tuple) -> tuple:
    if not right:
        return left
    end = len(left)
    while end and compare((left[end - 1],), right[:1]) < 0:
        end -= 1
    return left[:end] + right


def omega_power(degree: tuple) -> tuple:
    if len(degree) == 1 and isinstance(degree[0], Epsilon):
        return degree
    return (degree,)


def times_omega_power(value: tuple, degree: tuple) -> tuple:
    if not degree or not value:
        return value
    first = value[0]
    lead_degree = (first,) if isinstance(first, Epsilon) else first
    return omega_power(add(lead_degree, degree))


def largest_atom(value: tuple) -> Epsilon | None:
    while value:
        first = value[0]
        if isinstance(first, Epsilon):
            return first
        value = first
    return None


def graft(prefix: tuple, body: tuple, parent: int) -> tuple:
    """Attach the roots of a detached graph using low edges only."""
    offset = len(prefix)
    return prefix + tuple((p + offset if p else parent, q + offset if q else 0)
                          for p, q in body)


def read_standard(row: tuple, depths) -> tuple:
    """Read the CNF of a *standard* matrix. Detached zero-level subtrees suffice."""
    children = [[] for _ in range(len(row) + 1)]
    ends = list(range(len(row) + 1))
    for i in range(len(row), 0, -1):
        p = row[i - 1][0]
        ends[p] = max(ends[p], ends[i])
        children[p].append(i)
    for siblings in children:
        siblings.reverse()
    values = {}
    stack = [(i, False) for i in children[0]]
    while stack:
        i, ready = stack.pop()
        lows = [j for j in children[i] if not row[j - 1][1]]
        if not ready:
            stack.append((i, True))
            stack.extend((j, False) for j in lows)
            continue
        stop = lows[0] - 1 if lows else ends[i]
        base = ONE
        if stop > i:
            offset = i - 1
            seed = ((0, 0),) + tuple((p - offset, q - offset if q else 0)
                                     for p, q in row[i:stop])
            base = (Epsilon(seed, depths(seed)),)
        exponent = ZERO
        for j in lows:
            exponent = add(exponent, values[j])
        values[i] = times_omega_power(base, exponent)
    value = ZERO
    for i in children[0]:
        value = add(value, values[i])
    return value


def write_standard(value: tuple) -> tuple:
    """Encode an ordinal below the two-row limit as a literal standard matrix."""
    row = []
    stack = [(term, 0) for term in reversed(value)]
    while stack:
        term, parent = stack.pop()
        if isinstance(term, Epsilon):
            atom = term
            tail = ZERO
        else:
            atom = largest_atom(term)
            tail = term
            # Solve atom + tail = exponent. If the leading term exceeds this
            # atom, left-adding the atom is already absorbed.
            if atom is not None and compare(term[:1], (atom,)) == 0:
                tail = term[1:]
        offset = len(row)
        row.append((parent, 0))
        if atom is not None:
            row.extend((p + offset, q + offset if q else 0)
                       for p, q in atom.row[1:])
        stack.extend((t, offset + 1) for t in reversed(tail))
    return tuple(row)
