"""Root actions for a single-root program whose highs use the first two low parents."""

from dataclasses import dataclass
from importlib import import_module

one = import_module("bms-one-row.normalize")
L1, G1, L2, G2 = -1, -2, -3, -4
ROOT = 0


@dataclass(frozen=True, slots=True)
class Action:
    grade: tuple
    count: tuple
    epsilon_tail: tuple = ()
    low_tail: tuple = ()


def _append_high(state, count):
    if not state.grade:
        return Action(one.ONE, count)
    if state.grade == one.ONE:
        return Action(one.ONE, one.add(state.count, count))
    return Action(state.grade, state.count, one.add(state.epsilon_tail, count))


def _append_low(state, count):
    if not state.grade:
        return Action((), one.add(state.count, count))
    return Action(state.grade, state.count, state.epsilon_tail, one.add(state.low_tail, count))


def read(word, state):
    stack = [word]
    while stack:
        part = stack.pop()
        if part is None:
            continue
        if isinstance(part, one.Join):
            stack.extend((part.right, part.left))
        elif isinstance(part, one.Power):
            counts = one.counts(part)
            if G2 in counts:
                state = Action(one.add(state.grade, counts[G2]), one.ONE)
            elif L2 in counts:
                first = read(part.base, state)
                amount = one.times_omega_power(first.count, counts[L2])
                state = Action(first.grade, amount)
            elif G1 in counts:
                state = _append_high(state, counts[G1])
            elif L1 in counts:
                state = _append_low(state, counts[L1])
        elif part == ROOT:
            continue
        elif part == L1:
            state = _append_low(state, one.ONE)
        elif part == G1:
            state = _append_high(state, one.ONE)
        elif part == L2:
            state = Action(state.grade, one.times_omega_power(state.count, one.ONE))
        elif part == G2:
            state = Action(one.add(state.grade, one.ONE), one.ONE)
        else:
            raise ValueError("Unexpected pointer outside the two-port alphabet.")
    return state


def _trailing_roots(word):
    values = {None: (), ROOT: one.ONE, L1: (), G1: (), L2: (), G2: ()}
    stack = [(word, False)]
    while stack:
        part, ready = stack.pop()
        if part in values:
            continue
        counts = one.counts(part)
        if len(counts) == 1 and ROOT in counts:
            values[part] = counts[ROOT]
        elif isinstance(part, one.Power):
            values[part] = ()
        elif ready:
            right = one.counts(part.right)
            values[part] = (one.add(values[part.left], values[part.right])
                            if len(right) == 1 and ROOT in right else values[part.right])
        else:
            stack.extend(((part, True), (part.right, False), (part.left, False)))
    return values[word]


def action(row):
    if len(row) < 2 or row[1] not in ((1, 0), (1, 1)):
        return None
    tokens = []
    for p, q in row[2:]:
        if not p:
            tokens.append(ROOT)
        elif p in (1, 2) and q in (0, 1):
            tokens.append(((L1, G1), (L2, G2))[p - 1][q])
        elif p > 2 and not q:
            tokens.append(p - 2)
        else:
            return None
    base = Action(one.ONE if row[1][1] else (), one.ONE)
    word = one.coloured_word(tokens)
    return read(word, base), _trailing_roots(word)


def standard_leading(grade, count):
    """The root with count many jumps of this nonzero Veblen grade (< epsilon_0)."""
    extra = grade[1:] if all(term == () for term in grade) else grade
    prototype = tuple((p + 2, 0) if p else (2, 1)
                      for p in one.standard_pointers(extra))
    result = [(0, 0)]
    for degree in count:
        j = len(result) + 1
        result.append((1, 1))
        shift = j - 2
        result.extend((p + shift, q) for p, q in prototype)
        offset = len(result)
        result.extend((p + offset if p else j, 0)
                      for p in one.standard_pointers(degree))
    return tuple(result)
