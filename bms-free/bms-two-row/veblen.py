"""Veblen ranges and their indices in the two-row standard domain."""

from functools import lru_cache
from importlib import import_module

cnf = import_module("bms-two-row.epsilon_cnf")


@lru_cache(maxsize=4096)
def root_groups(seed, depths):
    """(grade, end, low tail) for the high children of a standard epsilon seed."""
    children = [[] for _ in range(len(seed) + 1)]
    for i, (p, _) in enumerate(seed, 1):
        children[p].append(i)
    result = []
    tops = children[1]
    for h, stop in zip(tops, tops[1:] + [len(seed) + 1]):
        assert seed[h - 1] == (1, 1)
        direct = children[h]
        count = ()
        grade = cnf.ONE
        tail = ()
        for j, end in zip(direct, direct[1:] + [stop]):
            q = seed[j - 1][1]
            if not q:
                tail = tuple((p - j + 1 if p != h else 0, b - j + 1 if b else 0)
                             for p, b in seed[j - 1:stop - 1])
                break
            if grade is None:
                continue
            inside = seed[j:end - 1]
            if q != 1 or any(seed[k - 1][1] for k in children[j]):
                grade = None
            else:
                forest = tuple((p - j, b - j if b else 0) for p, b in inside)
                degree = cnf.read_standard(forest, depths)
                count = cnf.add(count, cnf.omega_power(degree))
                grade = cnf.add(cnf.ONE, count)
        result.append((grade, stop - 1, tail))
    return tuple(result)


def gamma_floor(value, depths):
    eps = cnf.largest_atom(value)
    if eps is None:
        return None
    end = 1
    for g, stop, _ in root_groups(eps.row, depths):
        if g is not None:
            break
        end = stop
    if end > 1:
        row = eps.row[:end]
        return cnf.Epsilon(row, depths(row))
    return None


def floor_atom(value, grade, depths):
    """Largest value of phi_grade not above value, or None."""
    eps = cnf.largest_atom(value)
    if eps is None:
        return None
    end = 1
    regular = False
    for g, stop, _ in root_groups(eps.row, depths):
        if g is not None and cnf.compare(g, grade) < 0:
            break
        end = stop
        regular |= g is not None
    if end == 1:
        return None
    seed = eps.row[:end]
    result = cnf.Epsilon(seed, depths(seed))
    return result if regular or cnf.compare((result,), grade) >= 0 else None


def index(seed, grade, depths):
    """Index of a standard seed in the range of phi_grade, grade > 0."""
    value = ()
    started = False
    for g, stop, tail in root_groups(seed, depths):
        if g is None:
            block = seed[:stop]
            z = (cnf.Epsilon(block, depths(block)),)
            rel = cnf.compare(z, grade)
            started = rel >= 0
            value = z if rel > 0 else ()
        elif cnf.compare(g, grade) > 0:
            block = seed[:stop]
            value = (cnf.Epsilon(block, depths(block)),)
            started = True
        elif cnf.compare(g, grade) == 0:
            value = cnf.add(value, cnf.omega_power(cnf.read_standard(tail, depths)))
        else:
            raise ValueError("Seed is outside this Veblen range.")
    if not started and not value:
        raise ValueError("Seed is below the first value of this Veblen range.")
    if not started and all(term == () for term in value):
        return value[1:]
    return value


def at(grade, value, depths):
    if not grade:
        return cnf.write_standard(cnf.omega_power(value))
    fixed = floor_atom(value, cnf.add(grade, cnf.ONE), depths)
    if fixed is not None:
        row = list(fixed.row)
        count = value[1:] if cnf.compare(value[:1], (fixed,)) == 0 else value
    else:
        base = gamma_floor(grade, depths)
        row = list(base.row) if base is not None else [(0, 0)]
        at_first = base is not None and cnf.compare((base,), grade) == 0
        count = value + ((),) if not at_first and all(term == () for term in value) else value
    extra = grade[1:] if all(term == () for term in grade) else grade
    for term in count:
        degree = (term,) if isinstance(term, cnf.Epsilon) else term
        h = len(row) + 1
        row.append((1, 1))
        for summand in extra:
            power = (summand,) if isinstance(summand, cnf.Epsilon) else summand
            m = len(row) + 1
            row.append((h, 1))
            row.extend((p + m if p else m, q + m if q else 0)
                       for p, q in cnf.write_standard(power))
        offset = len(row)
        row.extend((p + offset if p else h, q + offset if q else 0)
                   for p, q in cnf.write_standard(degree))
    return tuple(row)


def jumps(grade, count, initial, depths):
    """Apply count strict jumps in the range of phi_grade."""
    if not count:
        return initial
    if not grade:
        return cnf.add(initial, count)
    before = floor_atom(initial, grade, depths)
    if before is None:
        target = count[1:] if all(term == () for term in count) else count
    else:
        target = cnf.add(index(before.row, grade, depths), count)
    seed = at(grade, target, depths)
    return (cnf.Epsilon(seed, depths(seed)),)


def maximum(*values):
    result = ()
    for value in values:
        if cnf.compare(result, value) < 0:
            result = value
    return result


def weighted_state(initial_high, steps, depths):
    """Root action of homogeneous four-letter blocks of arbitrary two-row length."""
    grade = cnf.ONE if initial_high else ()
    amount, bound, eps, low = cnf.ONE, (), (), ()
    for local, high, length in steps:
        if not length:
            continue
        if local and high:
            grade = cnf.add(grade, length)
            bound = jumps(grade, cnf.ONE, maximum(bound, amount, eps, low), depths)
            amount, eps, low = cnf.ONE, (), ()
        elif local:
            amount = cnf.times_omega_power(amount, length)
            bound = jumps(grade, amount, maximum(bound, eps, low), depths)
            eps, low = (), ()
        elif high:
            threshold = maximum(bound, low, amount if not grade else ())
            bound = jumps(cnf.ONE, length, threshold, depths)
            if not grade:
                grade, amount = cnf.ONE, length
            elif grade == cnf.ONE:
                amount = cnf.add(amount, length)
            else:
                eps = cnf.add(eps, length)
            low = ()
        else:
            bound = cnf.add(bound, length)
            if grade:
                low = cnf.add(low, length)
            else:
                amount = cnf.add(amount, length)
    return grade, amount, bound, eps, low


def apply_weighted(initial, state, depths):
    grade, amount, bound, eps, low = state
    value = jumps(grade, amount, initial, depths)
    value = jumps(cnf.ONE, eps, value, depths)
    return maximum(bound, cnf.add(value, low))
