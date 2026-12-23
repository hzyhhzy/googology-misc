"""Finite Veblen grades for marked two-row tables with private high leaves.

See finite-grades.zh-CN.md. Public entry points for unsplit input are in
normalize.py. Positions in the combinatorial test are numbered from one.
"""

from importlib import import_module

words = import_module("bms-two-row.param_words")
one, cnf = words.one, words.cnf
v = import_module("bms-two-row.veblen")
rename = import_module("bms-two-row.colored_gate").rename
HEAD = -5
LIMIT = ((0, 0), (1, 1), (2, 1), (3, 0))


def grade_leaf(row, leaf, grades):
    p, root = row[leaf-1]
    assert p == leaf-1 and 0 < root < p
    # cut is the nearest live address strictly to the right of s. An
    # incoming edge at i can cross some live cut iff i >= cut.
    inbound = [[] for _ in range(p-root)]
    for i in range(root+1, leaf):
        lo, hi = row[i-1]
        dest = hi or lo
        if root <= dest < p:
            inbound[dest-root].append(i)
    cut = p
    strength = 0
    for s in range(p-1, root-1, -1):
        incoming = inbound[s-root]
        if incoming and incoming[-1] >= cut:
            for i in incoming:
                if i >= cut:
                    strength = max(strength, grades[i-1])
            if s > root:
                cut = s
    return strength+1, cut


def profile(row):
    """Return grades and the first copying cut that disrupts an earlier leaf."""
    grades = [0]*len(row)
    guards = []
    for i, (p, q) in enumerate(row, 1):
        for c, h in guards:
            if (c <= q < h if q else c < p < h):
                return tuple(grades), (i, h, c)
        if q:
            grades[i-1], c = grade_leaf(row, i, grades)
            guards.append((c, i))
    return tuple(grades), None


def compare(row, expand):
    """Compare the rank of a fully split table to phi_omega(0)."""
    _, barrier = profile(row)
    if barrier is None:
        return -1
    if barrier[0] != len(row):
        return 1
    return 1 if profile(expand(row, 2))[1] else 0


def read(expr, reg, addr, depths, stride):
    """Consume instructions referencing addr. Tokens (target, grade), grade 0 = low."""
    stack = [expr]
    while stack:
        part = stack.pop()
        if part is None:
            continue
        if isinstance(part, one.Join):
            stack.extend((part.right, part.left))
        elif isinstance(part, one.Power):
            counts = one.counts(part)
            level = max((t % stride for t in counts if t//stride == addr), default=-1)
            if level < 0:
                reg = words.join(reg, part)
                continue
            reg = read(part.base, reg, addr, depths, stride)
            # The highest grade in a limit repetition absorbs all lower
            # grades after the first pass. Count it in the entire power.
            amount = counts[addr*stride + level]
            degree = (v.jumps(cnf.ONE * level, amount, one.counts(reg)[HEAD], depths)
                      if level else amount)
            reg = words.repeat(reg, degree)
        else:
            j, level = divmod(part, stride)
            if j != addr:
                reg = words.join(reg, part)
            elif level == 0:
                reg = words.repeat(reg, cnf.ONE)
            else:
                seed = v.jumps(cnf.ONE * level, cnf.ONE, one.counts(reg)[HEAD], depths)
                reg = words.repeat(reg, seed)
    return reg


def evaluate(row, grades, depths):
    stride = 1+max(grades, default=0)
    # The word library uses integer letters. Keep the stride constant
    # in this table so all tokens remain unambiguous.
    word = None
    for i in range(len(row), 0, -1):
        p, q = row[i-1]
        if q:
            word = words.join(stride*q + grades[i-1], word)
        else:
            if any(t//stride == i for t in one.counts(word)):
                word = rename(read(word, HEAD, i, depths, stride), HEAD, stride*p)
            else:
                word = words.join(stride*p, word)
    return cnf.write_standard(one.counts(word).get(0, ()))
