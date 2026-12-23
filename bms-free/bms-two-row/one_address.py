"""One distinct second-row target, arbitrary low edges and arbitrary roots.

See one-address.zh-CN.md.  The Omega calculation only measures the target
colour.  A separate low scan locates the last high and the unsaturated tail.
"""
from importlib import import_module

w = import_module("bms-two-row.param_words")
c = w.cnf
one = w.one
HIGH = -1
HEAD = -2
GREY = -3


def _cut(word):
    """Alphabet through the last high (or their sup), and the remaining word."""
    tail = None
    before = set()
    while HIGH in one.counts(word):
        if isinstance(word, one.Join):
            if HIGH in one.counts(word.right):
                before.update(one.counts(word.left))
                word = word.right
            else:
                tail = w.join(word.right, tail)
                word = word.left
        else:
            # Either a single high or a limit power with cofinal highs.
            before.update(one.counts(word))
            break
    before.discard(HIGH)
    return before, tail


def _relative(row, a, depths):
    """Return the coloured word of the suffix at a. External labels are 0..a-1."""
    # First compute the formal count of the first colour, ignoring other roots.
    lifted = [HEAD]
    for p, q in row[a:]:
        token = p - a + 1 if p >= a else GREY
        lifted.append(w.repeat(token, w.OMEGA) if q else token)
    formal = one.counts(w.unfolded(lifted))[HEAD]
    tree = w.encode_root_argument(formal)
    value = c.read_standard(tree, depths)
    principal = c.largest_atom(value)
    assert principal is not None

    # Second scan. Expose every internal high as a marker. Keep the low
    # controls at a until the part containing highs has been replaced.
    program = None
    for i in range(len(row), a, -1):
        p, q = row[i - 1]
        program = w.join(HIGH if q else p, program)
        if i in one.counts(program):
            program = w.scan(program, i)
    support, tail = _cut(program)
    support.add(row[a - 1][0])
    support.discard(a)
    palette = None
    for letter in sorted(support):
        palette = w.join(palette, letter)
    saturated = w.repeat(palette, (principal,))
    total = w.join(saturated, tail)
    return w.scan(total, a) if a in one.counts(tail) else total


def coloured_word(row, depths):
    """Nonpositive first pointers are root colours, except for reserved -1,-2,-3."""
    targets = {q for _, q in row if q}
    if len(targets) > 1:
        return None
    if not targets:
        word = w.unfolded([p for p, _ in row])
    else:
        a, = targets
        word = _relative(row, a, depths)
        word = w.unfolded([p for p, _ in row[:a - 1]], word)
    return word


def solve(row, depths):
    """Return standard pairs for a validated input with at most one high target."""
    if len({q for _, q in row if q}) > 1:
        return None
    return c.write_standard(one.counts(coloured_word(row, depths)).get(0, ()))
