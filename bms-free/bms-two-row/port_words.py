"""Evaluate low-copy programs with detached two-row pieces of ordinal length."""

from functools import cache
from importlib import import_module

words = import_module("bms-two-row.param_words")
cnf = words.cnf
one = words.one
LOW = -1
HIGH = -2


def _letters(label, length):
    result = None
    for term in length:
        degree = (term,) if isinstance(term, cnf.Epsilon) else term
        result = words.join(result, words.repeat(label, degree))
    return result


def _partition(row, start, allowed, solve_value, high_entries=False):
    n = len(row)

    @cache
    def suffix(i):
        if i > n:
            return ()
        letter = row[i - 1]
        p, q = letter
        if not allowed(p, q):
            return None
        roots = set()
        detached = []
        for j in range(i, n + 1):
            a, b = row[j - 1]
            if a < i:
                if (a, b) != letter:
                    break
                roots.add(j)
                detached.append((0, 0))
            else:
                # A high copy at a letter root would inherit its external q.
                if (b and b < i) or (q and b in roots):
                    break
                detached.append((a - i + 1, b - i + 1 if b else 0))
            if i == 1 and j == n:
                continue
            if any(i < x <= j for pair in row[j:] for x in pair):
                continue
            if high_entries and len(roots) != 1 and any(b == i for _, b in row[j:]):
                continue
            rest = suffix(j + 1)
            if rest is None:
                continue
            width = solve_value(tuple(detached))
            if width is None:
                continue
            return ((i, width),) + rest
        return None

    return suffix(start)


def program(row, at_root, solve_value):
    """Partition into boxes. Later low instructions may refer to box heads."""
    start = 2 if at_root else 1
    if start > len(row) or (at_root and any(not p for p, _ in row[1:])):
        return None
    partition = _partition(row, start, lambda p, q: not q or at_root and (p, q) == (1, 1),
                           solve_value)
    if partition is None:
        return None
    word = None
    for address, width in reversed(partition):
        p, q = row[address - 1]
        label = HIGH if q else LOW if at_root and p == 1 else p
        word = words.join(_letters(label, width), word)
        if address in one.counts(word):
            word = words.scan(word, address)
    return word


def diagonal_boxes(row, solve_value, arithmetic):
    """Diagonal outer instructions, with ordinal-weight inner blocks."""
    gates = import_module("bms-two-row.colored_gate")
    partition = _partition(row, 1, lambda p, q: not q or p == q and not row[p - 1][1],
                           solve_value, high_entries=True)
    if partition is None:
        return None
    word = None
    for i, width in reversed(partition):
        p, q = row[i - 1]
        label = 2 * p + bool(q)
        low, high = 2 * i, 2 * i + 1
        if high in one.counts(word):
            word = gates.read(word, _letters(gates.HEAD, width), low, high, *arithmetic)
            word = gates.rename(word, gates.HEAD, label)
        else:
            word = words.join(_letters(label, width), word)
            if low in one.counts(word):
                word = words.scan(word, low)
    return one.counts(word).get(0, ())


def root_value(word, exponent, next_epsilon, epsilon_at, epsilon_index, depths):
    """Read L as +1 and G as the strict next epsilon, continuously at limits."""
    stack = [word]
    while stack:
        part = stack.pop()
        if part == HIGH:
            row = next_epsilon(exponent)
            exponent = (cnf.Epsilon(row, depths(row)),)
        elif part == LOW:
            exponent = cnf.add(exponent, cnf.ONE)
        elif isinstance(part, one.Join):
            stack.extend((part.right, part.left))
        elif isinstance(part, one.Power):
            gates = one.counts(part.base).get(HIGH)
            if gates is None:
                exponent = cnf.add(exponent, one.counts(part)[LOW])
            else:
                first = root_value(part.base, exponent, next_epsilon, epsilon_at,
                                   epsilon_index, depths)
                floor = cnf.largest_atom(first)
                index = cnf.add(epsilon_index(floor.row),
                                cnf.times_omega_power(gates, part.degree))
                row = epsilon_at(index)
                exponent = (cnf.Epsilon(row, depths(row)),)
        else:
            raise ValueError("Unexpected external letter in a root word.")
    return exponent
