"""One-row ordinal words allowing formal uncountable epsilon parameters."""

from importlib import import_module

one = import_module("bms-one-row.normalize")
cnf = import_module("bms-two-row.epsilon_cnf")
OMEGA_ATOM = cnf.Epsilon((), ((float("inf"), 0),))
OMEGA = (OMEGA_ATOM,)


def join(left, right):
    if left is None:
        return right
    if right is None:
        return left
    if isinstance(right, one.Power) and left is right.base:
        return right
    combined = one.counts(left).copy()
    for c, count in one.counts(right).items():
        combined[c] = cnf.add(combined.get(c, ()), count)
    return one.Join(left, right, combined)


def repeat(word, degree):
    if word is None:
        return None
    if not degree:
        return word
    if isinstance(word, one.Power):
        degree = cnf.add(word.degree, degree)
        word = word.base
    counts = {c: cnf.times_omega_power(count, degree) for c, count in one.counts(word).items()}
    return one.Power(word, degree, counts)


def scan(word, marker):
    prefix = None
    pending = [word]
    while pending:
        part = pending.pop()
        if isinstance(part, tuple):
            prefix = repeat(prefix, part)
        elif marker not in one.counts(part):
            prefix = join(prefix, part)
        elif isinstance(part, int):
            prefix = repeat(prefix, cnf.ONE)
        elif isinstance(part, one.Join):
            pending.extend((part.right, part.left))
        else:
            degree = cnf.times_omega_power(one.counts(part.base)[marker], part.degree)
            pending.extend((degree, part.base))
    return prefix


def unfolded(tokens, suffix=None):
    word = suffix
    for col in range(len(tokens), 0, -1):
        word = join(tokens[col - 1], word)
        if col in one.counts(word):
            word = scan(word, col)
    return word


def single_high_target_value(row):
    if not row or row[0] != (0, 0) or any(p == 0 or q > 1 for p, q in row[1:]):
        raise ValueError("Requires a single root and all nonzero high targets equal to 1.")
    tokens = [repeat(p, OMEGA) if q else p for p, q in row]
    return one.counts(unfolded(tokens))[0]


def encode_root_argument(value):
    """Write the finite Omega-CNF of the root argument as a common-target tree."""
    if len(value) != 1:
        raise ValueError("The uncollapsed root value must be additively principal.")
    first = value[0]
    degree = (first,) if isinstance(first, cnf.Epsilon) else first
    result = [(0, 0)]
    stack = [(term, 1) for term in reversed(degree)]
    while stack:
        term, parent = stack.pop()
        if isinstance(term, cnf.Epsilon):
            assert term == OMEGA_ATOM
            high, tail = 1, ()
        else:
            high = 1 if cnf.largest_atom(term) is not None else 0
            tail = term[1:] if high and term[:1] == OMEGA else term
        result.append((parent, high))
        i = len(result)
        stack.extend((t, i) for t in reversed(tail))
    return tuple(result)
