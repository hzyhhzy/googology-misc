"""Eliminate an internal diagonal high to a low root in a coloured ordinal word."""

from importlib import import_module

words = import_module("bms-two-row.param_words")
one = words.one
cnf = words.cnf
HEAD = -5
ROOT_COLOR = -6


def read(instructions, word, low, high, next_epsilon, epsilon_at, epsilon_index, depths):
    def atom(seed):
        return (cnf.Epsilon(seed, depths(seed)),)

    stack = [instructions]
    while stack:
        part = stack.pop()
        if part is None:
            continue
        if isinstance(part, one.Join):
            stack.extend((part.right, part.left))
        elif isinstance(part, one.Power):
            counts = one.counts(part)
            if low not in counts and high not in counts:
                word = words.join(word, part)
                continue
            after = read(part.base, word, low, high, next_epsilon, epsilon_at, epsilon_index, depths)
            if high in counts:
                head = one.counts(after)[HEAD]
                floor = cnf.largest_atom(head)
                index = cnf.add(epsilon_index(floor.row), counts[high])
                degree = atom(epsilon_at(index))
            else:
                degree = counts[low]
            word = words.repeat(after, degree)
        elif part == low:
            word = words.repeat(word, cnf.ONE)
        elif part == high:
            degree = atom(next_epsilon(one.counts(word)[HEAD]))
            word = words.repeat(word, degree)
        else:
            word = words.join(word, part)
    return word


def rename(word, old, label):
    values = {old: label}
    stack = [(word, False)]
    while stack:
        item, ready = stack.pop()
        if item in values:
            continue
        if isinstance(item, int):
            values[item] = item
        elif isinstance(item, one.Join):
            if ready:
                values[item] = words.join(values[item.left], values[item.right])
            else:
                stack.extend(((item, True), (item.right, False), (item.left, False)))
        elif ready:
            values[item] = words.repeat(values[item.base], item.degree)
        else:
            stack.extend(((item, True), (item.base, False)))
    return values[word]


def _column(word, j, label, arithmetic):
    low, high = 2 * j, 2 * j + 1
    if high in one.counts(word):
        output = read(word, HEAD, low, high, *arithmetic)
        return rename(output, HEAD, label)
    output = words.join(label, word)
    return words.scan(output, low) if low in one.counts(output) else output


def _evaluate(row, first, last, suffix, arithmetic, mark_first=False):
    word = suffix
    for j in range(last, first - 1, -1):
        p, q = row[j - 1]
        label = ROOT_COLOR if mark_first and j == first else 2 * p + bool(q)
        word = _column(word, j, label, arithmetic)
    return word


def ordinal_value(row, next_epsilon, epsilon_at, epsilon_index, depths):
    """All highs diagonal, with a low target; arbitrary crossing and multiple roots."""
    if any(q and (q != p or row[q - 1][1]) for p, q in row):
        return None
    word = _evaluate(row, 1, len(row), None, (next_epsilon, epsilon_at, epsilon_index, depths))
    return one.counts(word).get(0, ())


def growing_gate(prefix, parent):
    """Does varying a final low graft at parent enter a diagonal high scan?"""
    fixed = set()
    repeated = set()
    for j in range(len(prefix), 0, -1):
        p, q = prefix[j - 1]
        low, high = 2 * j, 2 * j + 1
        fixed.difference_update((low, high))
        fixed.add(2 * p + bool(q))
        if j == parent:
            repeated, fixed = fixed, set()
        elif high in repeated:
            return True
        elif low in repeated:
            repeated.remove(low)
            repeated.update(fixed)
            fixed = set()
    return False


def one_return(row, next_epsilon, epsilon_at, epsilon_index, depths, zeta):
    """One terminal mixed return after diagonal highs at low targets."""
    if not row:
        return None
    parent, root = row[-1]
    if not root or row[root - 1][1] or any(
            q and (p != q or row[q - 1][1]) for p, q in row[:-1]):
        return None
    arithmetic = next_epsilon, epsilon_at, epsilon_index, depths
    registers = {}
    initial = None
    for j in range(len(row) - 1, root - 1, -1):
        p, q = row[j - 1]
        label = ROOT_COLOR if j == root else 2 * p + bool(q)
        initial = _column(initial, j, label, arithmetic)
        registers[j] = initial
    period = initial
    active = rename(period, ROOT_COLOR, 2 * parent)
    fixed = None
    height = cnf.ONE
    used = []
    for j in range(len(row) - 1, root - 1, -1):
        p, q = row[j - 1]
        label = ROOT_COLOR if j == root else 2 * p + bool(q)
        live = one.counts(active)
        low, high = 2 * j, 2 * j + 1
        if high in live:
            return zeta
        if low in live:
            used.append(j)
            height = cnf.times_omega_power(live[low], height)
            fixed = words.join(fixed, active)
            active = _column(fixed, j, label, arithmetic)
            fixed = None
        else:
            fixed = _column(fixed, j, label, arithmetic)
    assert fixed is None  # The low-parent chain from parent reaches root.
    seed = next_epsilon(height)
    bound = (cnf.Epsilon(seed, depths(seed)),)
    # A register replayed by a low can be cut at its pending internal controls.
    # Every intervening exterior segment fits into a copy of the initial word.
    for j in used:
        for tag, count in one.counts(registers[j]).items():
            if tag >= 2 * root and (tag % 2 or cnf.compare(count, bound) >= 0):
                return None
    outer = rename(period, ROOT_COLOR, 2 * row[root - 1][0])
    result = _evaluate(row, 1, root - 1, words.repeat(outer, bound), arithmetic)
    return cnf.write_standard(one.counts(result)[0])
