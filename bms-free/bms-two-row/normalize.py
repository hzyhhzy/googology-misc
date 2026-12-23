"""Normalize finite two-row BMS with explicitly marked parents."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from importlib import import_module
from pathlib import Path
import sys

# The sibling package supplies hereditary CNF and the coloured one-row scan.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
one = import_module("bms-one-row.normalize")
ordinals = import_module("bms-two-row.epsilon_cnf")
cover = import_module("bms-two-row.cover")
ports = import_module("bms-two-row.port_words")
two_ports = import_module("bms-two-row.two_ports")
colored_gate = import_module("bms-two-row.colored_gate")
veblen = import_module("bms-two-row.veblen")
one_address = import_module("bms-two-row.one_address")
address_blocks = import_module("bms-two-row.address_blocks")
root_actions = import_module("bms-two-row.root_actions")
finite_grades = import_module("bms-two-row.finite_grades")
tower = import_module("bms-two-row.tower")
notation = tower.ordinals
templates = import_module("bms-two-row.tower_templates")

HEAVY = -1
Row = tuple[tuple[int, int], ...]
SQUARE = ((0, 0), (1, 1), (1, 0), (3, 3))
EPSILON_AT_EPSILON_ZERO = ((0, 0), (1, 1), (2, 0), (3, 3))
ZETA_ZERO = ((0, 0), (1, 1), (2, 1))
# The two cofinal simulations for this crossing are in five-column-U.zh-CN.md.
INTERLEAVED_U = ((0, 0), (0, 0), (1, 1), (2, 2), (3, 3))
INTERLEAVED_U_STANDARD = ((0, 0), (1, 1), (2, 2), (3, 1), (4, 4))
INTERLEAVED_U_FIRST = ((0, 0), (0, 0), (1, 1), (2, 2), (3, 1), (2, 2))
# See six-column-V.zh-CN.md for the two cofinal bounds.
INTERLEAVED_V = INTERLEAVED_U + ((4, 4),)
INTERLEAVED_V_STANDARD = ((0, 0), (1, 1), (2, 2), (3, 3), (4, 2), (5, 5))


@dataclass(frozen=True)
class NormalForm:
    coefficient: tuple
    remainder: tuple
    pointers: Row


@dataclass(frozen=True)
class AtLeastSquare:
    reason: str
    earlier_high: int
    column: int


@dataclass(frozen=True)
class StandardAboveSquare:
    pointers: Row


KNOWN_NAMES = {SQUARE: "epsilon_0^2", EPSILON_AT_EPSILON_ZERO: "epsilon_(epsilon_0)",
               finite_grades.LIMIT: "phi_omega(0)",
               ZETA_ZERO: "zeta_0"}


def validate(row: Row) -> None:
    for j, (low, high) in enumerate(row, 1):
        if any(type(p) is not int or not 0 <= p < j for p in (low, high)):
            raise ValueError(f"Column {j} requires two integers in [0, {j}).")
        if high:
            ancestor = low
            while ancestor > high:
                ancestor = row[ancestor - 1][0]
            if ancestor != high:
                raise ValueError(f"Column {j}: {high} is outside its first-row ancestor chain.")


def expand(row: Row, index: int) -> Row:
    """One actual pointer expansion. Index zero deletes the last column."""
    if type(index) is not int or index < 0:
        raise ValueError("A fundamental-sequence index must be a nonnegative integer.")
    if not row:
        return ()
    low, high = row[-1]
    root = high or low
    prefix = list(row[:-1])
    if not root:
        return tuple(prefix)
    block = row[root - 1 : -1]
    length = len(block)
    for copy in range(1, index + 1):
        offset = copy * length
        for j, (p, q) in enumerate(block):
            if j == 0 and high:
                p = low + offset - length
            elif p >= root:
                p += offset
            if q >= root:
                q += offset
            prefix.append((p, q))
    return tuple(prefix)


def component_start(row: Row, end: int) -> int:
    """Start of the last first-row interval component through column end."""
    start = end
    j = end
    while j >= start:
        parent = row[j - 1][0]
        if parent:
            start = min(start, parent)
        j -= 1
    return start


def weighted_value(word):
    """Evaluate the coloured word in ordinals epsilon_0*a + b."""
    values = {None: ((), ()), one.UNIT: ((), one.ONE), HEAVY: (one.ONE, ())}
    pending = [(word, False)]
    while pending:
        node, visited = pending.pop()
        if node in values:
            continue
        if isinstance(node, one.Join):
            if not visited:
                pending.extend(((node, True), (node.right, False), (node.left, False)))
                continue
            a, b = values[node.left]
            c, d = values[node.right]
            values[node] = (one.add(a, c), d) if c else (a, one.add(b, d))
        elif isinstance(node, one.Power):
            if not visited:
                pending.extend(((node, True), (node.base, False)))
                continue
            a, b = values[node.base]
            if a:
                values[node] = (one.times_omega_power(a, node.degree), ())
            else:
                values[node] = ((), one.times_omega_power(b, node.degree))
        else:
            raise ValueError("Unexpected unresolved pointer in coloured word.")
    return values[word]


def standard_pointers(coefficient: tuple, remainder: tuple) -> Row:
    result = []

    def append_forest(ordinal, parent):
        offset = len(result)
        for p in one.standard_pointers(ordinal):
            result.append((offset + p if p else parent, 0))

    for exponent in coefficient:
        root = len(result) + 1
        result.extend(((0, 0), (root, root)))
        append_forest(exponent, root)
    append_forest(remainder, 0)
    return tuple(result)


def blocks_or_obstruction(row: Row) -> dict[int, int] | AtLeastSquare:
    interior = [0] * (len(row) + 1)
    ends = {}
    last_high = 0
    for column, (low, high) in enumerate(row, 1):
        if high:
            start = component_start(row, column)
            if start <= last_high:
                return AtLeastSquare("two high columns in one component", last_high, column)
            ends[start] = column
            for j in range(start + 1, column + 1):
                interior[j] = column
            last_high = column
        elif interior[low]:
            return AtLeastSquare("later pointer enters a block interior", interior[low], column)
    return ends


def normalize_below_square(row: Row) -> NormalForm | AtLeastSquare:
    validate(row)
    ends = blocks_or_obstruction(row)
    if isinstance(ends, AtLeastSquare):
        return ends

    tokens = []
    positions = {}
    column = 1
    while column <= len(row):
        positions[column] = len(tokens) + 1
        if column in ends:
            tokens.append(HEAVY)
            column = ends[column] + 1
        else:
            low = row[column - 1][0]
            tokens.append(positions[low] if low else one.UNIT)
            column += 1
    a, b = weighted_value(one.coloured_word(tokens))
    return NormalForm(a, b, standard_pointers(a, b))


def boundary_profile(row: Row, fixed: int, width: int, blocks: dict[int, int]) -> tuple:
    """State at a block boundary, keeping fixed-prefix and most-recent addresses."""
    interior = {i for start, end in blocks.items() for i in range(start + 1, end + 1)}
    components = []
    end = len(row)
    while end:
        start = component_start(row, end)
        has_high = any(row[i - 1][1] for i in range(start, end + 1))
        live = tuple((i == start, i in interior) for i in range(start, end + 1)
                     if i <= fixed or i > len(row) - width)
        if not live and components and not components[-1][1]:
            has_high = has_high or components.pop()[0]
        components.append((has_high, live))
        end = start - 1
    return tuple(reversed(components))


def compare_with_square(row: Row) -> int:
    """Compare the exact expansion rank with epsilon_0 squared (-1, 0 or 1)."""
    validate(row)
    obstruction = blocks_or_obstruction(row)
    if not isinstance(obstruction, AtLeastSquare):
        return -1
    if obstruction.column < len(row) or not row[-1][1]:
        # An obstructed proper prefix, or the obstructed prefix of child [1].
        return 1
    root = row[-1][1]
    width = len(row) - root
    seen = set()
    k = 0
    while True:
        child = expand(row, k)
        blocks = blocks_or_obstruction(child)
        if isinstance(blocks, AtLeastSquare):
            return 1
        profile = boundary_profile(child, root - 1, width, blocks)
        if profile in seen:
            return 0
        seen.add(profile)
        k += 1


def prune_unused_roots(row: Row) -> Row:
    """Erase finite successor padding, including a dispensable last low target."""
    end = len(row)
    while end and row[end - 1] == (0, 0):
        end -= 1
    if not end:
        return row
    low, high = row[end - 1]
    protected = {target for col in row[:end - 1] for target in col if target}
    if high:
        protected.update((low, high))
    removed = {i for i, col in enumerate(row[:end - 1], 1)
               if col == (0, 0) and i not in protected}
    if not removed:
        return row
    if not high:
        # The projection of the repeated block must contain at least one column.
        kept_target = next((i for i in range(low, end) if i not in removed), None)
        if kept_target is None:
            removed.discard(low)
        else:
            low = kept_target
    positions = {0: 0}
    result = []
    for i, (p, q) in enumerate(row, 1):
        if i in removed:
            continue
        if i == end:
            p = low
        result.append((positions[p], positions[q]))
        positions[i] = len(result)
    return tuple(result)


def pointer_depths(row: Row) -> Row:
    depths = [(-1, -1)]
    for p, q in row:
        depths.append((depths[p][0] + 1, depths[q][1] + 1))
    return tuple(depths[1:])


def fold_low_period(row: Row) -> Row:
    """Keep one period if the terminal low instruction repeats whole copies."""
    end = len(row)
    while end and row[end - 1] == (0, 0):
        end -= 1
    if not end or row[end - 1][1]:
        return row
    start = row[end - 1][0]
    block = row[start - 1 : end - 1]
    length = len(block)
    for period in range(1, length // 2 + 1):
        if length % period:
            continue
        for j in range(period, length):
            shift = j - j % period
            prototype = block[j % period]
            if block[j] != tuple(t + shift if t >= start else t for t in prototype):
                break
        else:
            return row[:start - 1 + period] + row[end - 1:]
    return row


def is_reachable(row: Row) -> bool:
    """Decide literal standardness by descent from the two-row diagonal."""
    target = pointer_depths(row)
    state = tuple((i, i) for i in range(len(row)))
    state_depths = pointer_depths(state)
    while state_depths > target:
        for k in range(len(row) + 2):
            child = expand(state, k)
            child_depths = pointer_depths(child)
            if child_depths >= target:
                state, state_depths = child, child_depths
                break
            # All later children extend this prefix, or equal this successor child.
            if len(child) >= len(row) or state[-1] == (0, 0):
                return False
        else:
            return False
    return state == row


def lex_ceiling(row: Row) -> Row:
    """Least standard matrix at or above this finite numeric lexicographic cut."""
    target = pointer_depths(row)
    state = tuple((i, i) for i in range(len(row)))
    while pointer_depths(state) > target:
        for k in range(len(row) + 2):
            child = expand(state, k)
            if pointer_depths(child) >= target:
                state = child
                break
            if len(child) >= len(row) or state[-1] == (0, 0):
                return state
        else:
            return state
    return state


def next_epsilon(value: tuple) -> Row:
    greatest = ordinals.largest_atom(value)
    if greatest is None:
        return ((0, 0), (1, 1))
    return lex_ceiling(greatest.row + ((1, 1),))


def _body_after(row: Row, port: int, end: int) -> Row | None:
    """Detach columns after port through end, with every exterior edge low to port."""
    result = []
    for p, q in row[port:end]:
        if p < port or (q and q <= port):
            return None
        result.append((p - port, q - port if q else 0))
    return tuple(result)


@lru_cache(maxsize=4096)
def epsilon_index(seed: Row) -> tuple:
    """Index of a standard epsilon seed in the enumeration starting with epsilon_0."""
    children = [i for i, (p, _) in enumerate(seed, 1) if p == 1]
    boundaries = children[1:] + [len(seed) + 1]
    index = ()
    has_base = False
    for child, boundary in zip(children, boundaries):
        body = _body_after(seed, child, boundary - 1)
        if body is None:
            fixed = seed[:boundary - 1]
            index = (ordinals.Epsilon(fixed, pointer_depths(fixed)),)
            has_base = True
        else:
            width = ordinals.read_standard(body, pointer_depths)
            index = ordinals.add(index, ordinals.omega_power(width))
    if not has_base and index and all(x == () for x in index):
        return index[1:]
    return index


@lru_cache(maxsize=2048)
def epsilon_at(index: tuple) -> Row:
    """Find the standard epsilon with the specified standard ordinal index."""
    value = index
    fixed = None
    while True:
        atom = ordinals.largest_atom(value)
        if atom is None:
            break
        value = epsilon_index(atom.row)
        if ordinals.compare(value, (atom,)) == 0:
            fixed = atom
            break
    if fixed is None:
        result = [(0, 0)]
        count = index + ((),) if all(term == () for term in index) else index
    else:
        result = list(fixed.row)
        count = index[1:] if ordinals.compare(index[:1], (fixed,)) == 0 else index
    for principal in count:
        degree = (principal,) if isinstance(principal, ordinals.Epsilon) else principal
        j = len(result) + 1
        result.append((1, 1))
        result.extend((p + j if p else j, q + j if q else 0)
                      for p, q in ordinals.write_standard(degree))
    return tuple(result)


def _high_group(row: Row, solve) -> Row | None:
    """A root high letter repeated by an arbitrary detached two-row body."""
    if any(not p for p, _ in row[1:]):
        return None
    for j in range(len(row), 1, -1):
        if row[j - 1] != (1, 1):
            continue
        body = _body_after(row, j, len(row))
        if body is None:
            continue
        width = _as_value(solve(body))
        before = _as_value(solve(row[:j - 1]))
        if before is None or width is None:
            continue
        count = ordinals.omega_power(width)
        atom = ordinals.largest_atom(before)
        if atom is not None:
            index = ordinals.add(epsilon_index(atom.row), count)
        else:
            index = count if width else ()
        return epsilon_at(index)
    return None


GATE = -2  # Both pointers to the first column.
ROOT_LOW = -1  # Only the first pointer to the first column.


def root_word(row: Row):
    """Leave external instructions at the first column as distinct letters."""
    tokens = []
    for low, high in row[1:]:
        if high:
            if (low, high) != (1, 1):
                raise ValueError("A high instruction in this word must be (1,1).")
            tokens.append(GATE)
        else:
            tokens.append(ROOT_LOW if low == 1 else max(0, low - 1))
    return one.coloured_word(tokens)


def root_word_counts(word) -> tuple:
    """Count G, then L in the suffix after all G, then A after all G and L."""
    z, unit = one.ZERO, one.ONE
    values = {None: (z, z, z), GATE: (unit, z, z),
              ROOT_LOW: (z, unit, z), one.UNIT: (z, z, unit)}
    pending = [(word, False)]
    while pending:
        node, visited = pending.pop()
        if node in values:
            continue
        if not visited:
            pending.append((node, True))
            if isinstance(node, one.Join):
                pending.extend(((node.left, False), (node.right, False)))
            else:
                pending.append((node.base, False))
        elif isinstance(node, one.Join):
            g, l, a = values[node.left]
            h, m, b = values[node.right]
            values[node] = (one.add(g, h), m if h else one.add(l, m),
                            b if h or m else one.add(a, b))
        else:
            g, l, a = values[node.base]
            if g:
                values[node] = (one.times_omega_power(g, node.degree), z, z)
            elif l:
                values[node] = (z, one.times_omega_power(l, node.degree), z)
            else:
                values[node] = (z, z, one.times_omega_power(a, node.degree))
    return values[word]


def append_low_forest(row: Row, ordinal: tuple, parent: int) -> Row:
    offset = len(row)
    return row + tuple((p + offset if p else parent, 0)
                       for p in one.standard_pointers(ordinal))


def epsilon_principal(gates: tuple, exponent: tuple) -> Row:
    """C(gates) with an ordinary forest for exponent attached to column 1."""
    body = tuple((p + 1, 0) if p else (1, 1) for p in one.standard_pointers(gates))
    return append_low_forest(((0, 0),) + body, exponent, 1)


def recurring_root_letters(prefix: Row, root: int) -> tuple[bool, bool]:
    """Which of G and L contribute within the block of a terminal high copy?"""
    last_gate = last_low = 0
    for j in range(2, len(prefix) + 1):
        p, q = prefix[j - 1]
        if q:
            last_gate = j
        elif p == 1:
            last_low = j
        elif p > 1:
            if last_gate >= p:
                last_gate = j
            if last_low >= p:
                last_low = j
    return last_gate >= root, last_low >= root


def normalize_at_first_root(row: Row) -> Row | None:
    """A common high target, optionally followed by one high copying a low root."""
    if not row:
        return ()
    _, q = row[-1]
    single_copy = q > 1 and row[q - 1][1] == 0
    prefix = row[:-1] if single_copy else row
    if any(h and (l, h) != (1, 1) for l, h in prefix):
        return None
    gates, exponent, tail = root_word_counts(root_word(prefix))
    if not gates:
        if single_copy:
            return ((0, 0), (1, 1))
        return tuple((t, 0) for t in one.normalize(tuple(l for l, _ in row)))
    if single_copy:
        growing_gates, growing_lows = recurring_root_letters(prefix, q)
        if growing_gates:
            return EPSILON_AT_EPSILON_ZERO
        if growing_lows:
            base = epsilon_principal(gates, one.ZERO)
            child = len(base) + 1
            return base + ((1, 0), (child, child))
        base = epsilon_principal(gates, exponent)
        new_root = len(base) + 1
        return base + ((0, 0), (new_root, new_root))
    return append_low_forest(epsilon_principal(gates, exponent), tail, 0)


def homogeneous_suffixes(row: Row):
    """Replace a one-row suffix over a single external parent pair by its CNF."""
    for start in range(2, len(row)):
        letter = row[start - 1]
        parents = []
        for pair in row[start - 1:]:
            low, high = pair
            if pair == letter:
                parents.append(0)
            elif not high and low >= start:
                parents.append(low - start + 1)
            else:
                break
        else:
            canonical = one.normalize(parents)
            if canonical != tuple(parents):
                yield row[:start - 1] + tuple(
                    (p + start - 1, 0) if p else letter for p in canonical)


def normalize_root_children(row: Row) -> Row | None:
    """A high returns to root 1 through a suffix with only root 1 as an external target."""
    if not row:
        return None
    p, q = row[-1]
    if q != 1 or p <= 1:
        return None
    if any(not low or (high and (low, high) != (1, 1)) for low, high in row[1:-1]):
        return None
    if any(1 < low < p for low, _ in row[p - 1:-1]):
        return None
    if any(high for _, high in row[p - 1:-1]):
        return ZETA_ZERO
    gates = one.counts(root_word(row[:p - 1])).get(GATE, one.ZERO)
    return epsilon_principal(one.add(gates, one.ONE), one.ZERO)


def normalize_repeated_atom(row: Row) -> Row | None:
    """Recognize a one-row program whose roots are copies of one two-row block."""
    if row[:2] != ((0, 0), (1, 1)):
        return None
    for width in range(2, len(row)):
        if row[width - 1][0] == 0:
            break
        atom = row[:width]
        tokens = []
        addresses = {}
        i = 0
        while i < len(row):
            low, high = row[i]
            addresses[i + 1] = len(tokens) + 1
            if not low:
                if i + width > len(row) or any(
                    row[i + j] != (p + i if p else 0, q + i if q else 0)
                    for j, (p, q) in enumerate(atom)
                ):
                    break
                tokens.append(0)
                i += width
            elif not high and low in addresses:
                tokens.append(addresses[low])
                i += 1
            else:
                break
        else:
            if not is_reachable(atom + ((1, 1),)):
                continue
            normalized = []
            for degree in one.ordinal_value(tokens):
                component = append_low_forest(atom, degree, 1)
                offset = len(normalized)
                normalized.extend((p + offset if p else 0, q + offset if q else 0)
                                  for p, q in component)
            return tuple(normalized)
    return None


def _previous_algorithms(row: Row) -> NormalForm | StandardAboveSquare | AtLeastSquare:
    result = normalize_below_square(row)
    if isinstance(result, NormalForm):
        return result
    end = len(row)
    while end and row[end - 1] == (0, 0):
        end -= 1
    tail = row[end:]
    candidate = row[:end]
    if compare_with_square(candidate) == 0:
        return StandardAboveSquare(SQUARE + tail)
    while True:
        at_root = normalize_at_first_root(candidate)
        if at_root is not None:
            return StandardAboveSquare(at_root + tail)
        children = normalize_root_children(candidate)
        if children is not None:
            return StandardAboveSquare(children + tail)
        shorter = fold_low_period(prune_unused_roots(candidate))
        if len(shorter) == len(candidate):
            break
        candidate = shorter
    if is_reachable(candidate):
        return StandardAboveSquare(candidate + tail)
    repeated = normalize_repeated_atom(candidate)
    if repeated is not None:
        return StandardAboveSquare(repeated + tail)
    for rewritten in homogeneous_suffixes(candidate):
        at_root = normalize_at_first_root(rewritten) or normalize_root_children(rewritten)
        if at_root is not None:
            return StandardAboveSquare(at_root + tail)
        if is_reachable(rewritten):
            return StandardAboveSquare(rewritten + tail)
    return result


def _as_value(result):
    if not isinstance(result, AtLeastSquare):
        return ordinals.read_standard(result.pointers, pointer_depths)
    return None


def _port_arithmetic(row: Row, solve) -> Row | None:
    def value(body):
        return _as_value(solve(body))

    word = ports.program(row, False, value)
    if word is not None:
        return ordinals.write_standard(one.counts(word)[0])
    word = ports.program(row, True, value)
    if word is not None:
        exponent = ports.root_value(word, (), next_epsilon, epsilon_at,
                                    epsilon_index, pointer_depths)
        return ordinals.write_standard(ordinals.omega_power(exponent))
    return None


def normalize_two_ports(row: Row) -> Row | None:
    result = two_ports.action(row)
    if result is None:
        return None
    state, remainder = result
    if not state.grade:
        return tuple((p, 0) for p in one.normalize(tuple(p for p, _ in row)))
    leading = two_ports.standard_leading(state.grade, state.count)
    exponent = (ordinals.Epsilon(leading, pointer_depths(leading)),)
    if state.epsilon_tail:
        index = ordinals.add(epsilon_index(leading), state.epsilon_tail)
        seed = epsilon_at(index)
        exponent = (ordinals.Epsilon(seed, pointer_depths(seed)),)
    principal = ordinals.omega_power(ordinals.add(exponent, state.low_tail))
    return ordinals.write_standard(ordinals.add(principal, remainder))


def normalize_colored_gate(row: Row) -> Row | None:
    value = colored_gate.ordinal_value(row, next_epsilon, epsilon_at, epsilon_index, pointer_depths)
    if value is None:
        return None
    return ordinals.write_standard(value)


def diagonal_lower_bound(row: Row) -> Row:
    """A reachable lower bound obtained by shortening private high leaves' low edges."""
    split = split_high_columns(row)
    shadow = tuple((q, q) if q else (p, 0) for p, q in split)
    return normalize_colored_gate(shadow)


def target_diagonal(row: Row) -> Row:
    """A strict uniform upper bound in terms of the number of distinct high targets."""
    width = 2 + len({q for _, q in row if q})
    return tuple((i, i) for i in range(width))


def structural_bounds(row: Row) -> tuple[Row, Row]:
    """Inclusive rank bounds from chains, expansion target counts and certified short hosts."""
    if not row:
        return (), ()
    height = max(q for _, q in pointer_depths(row))
    lower = [tuple((j, j) for j in range(height + 1)), diagonal_lower_bound(row)]
    upper = [tuple((j, j) for j in range(len(row))), target_diagonal(row)]
    p, q = row[-1]
    before = {b for _, b in row[:-1] if b}
    if p and all(b < (q or p) for b in before):
        upper.append(tuple((j, j) for j in range(len(before) + 2)))
    if len(row) == 5:
        mask = _mask(row)
        need, have = _lowering_masks(row)
        for _, m, _, candidate, r, h in _short_library(5):
            if m & mask == m or r & have == r:
                lower.append(candidate)
            if m & mask == mask or need & h == need:
                upper.append(candidate)
    return max(lower, key=pointer_depths), min(upper, key=pointer_depths)


def target_host(row: Row):
    """A concrete standard host and an ordered embedding below the target-count bound."""
    targets = sorted({q for _, q in row if q})
    m = len(targets)
    state = expand(target_diagonal(row), len(row) + m + 1)
    anchors = list(range(1, m + 1))
    for index in range(m - 1, -1, -1):
        anchor = anchors[index]
        p, q = state[-1]
        while q != anchor:
            q = state[q - 1][1]
            assert q
            # One true expansion and truncation to the former width.
            state = state[:-1] + ((p, q),)
        shift = len(state) - anchor
        state = expand(state, 1)
        for t in range(index, m):
            anchors[t] += shift
    fixed = dict(zip(targets, anchors))
    images = []
    last = 0
    for i in range(1, len(row) + 1):
        last = fixed.get(i, last + 1)
        images.append(last)
    return state, tuple(images)


def diagonal_onset(row: Row) -> Row | None:
    """Exactly a diagonal when the terminal return starts a new level of high ancestry."""
    if not row or not row[-1][1]:
        return None
    r = row[-1][1]
    ancestors = set()
    q = row[r - 1][1]
    while q:
        ancestors.add(q)
        q = row[q - 1][1]
    if ancestors == {q for _, q in row[:-1] if q}:
        return tuple((i, i) for i in range(len(ancestors) + 2))
    return None


def diagonal_after_local_highs(row: Row) -> Row | None:
    """Recognize D3 using the private diagonal leaves of local-high-D3.zh-CN.md.

    The last high copies from r > 1. Each previous second edge outside
    the first root must be a private (b,b) just after a low b. Redirecting
    those edges to 1 gives the upper bound. The lower witness is either
    the high chain 1,r,n or its split version 1,r,i,n.
    """
    if not row or row[-1][1] <= 1 or any(not p for p, _ in row[1:]):
        return None
    r = row[-1][1]
    used = {j for pair in row for j in pair}
    below = [False] * (len(row)+1)
    witness = False
    for i, (p, q) in enumerate(row[:-1], 1):
        if q > 1 and (p != q or q != i-1 or row[q-1][1] or i in used):
            return None
        below[i] = i == r or below[p]
        if below[i] and q == 1:
            witness = True
    return ((0, 0), (1, 1), (2, 2)) if witness else None


def normalize_last_root_return(row: Row) -> Row | None:
    """One arbitrary terminal return to root 1 after a single-root diagonal program."""
    if not row or row[-1][1] != 1:
        return None
    prefix = row[:-1]
    if any(not p for p, _ in prefix[1:]) or any(
            q and (p != q or row[q - 1][1]) for p, q in prefix):
        return None
    if colored_gate.growing_gate(prefix, row[-1][0]):
        return ZETA_ZERO
    first = normalize_colored_gate(expand(row, 1))
    return next_epsilon(ordinals.read_standard(first, pointer_depths))


def split_high_columns(row: Row, selected=None) -> Row:
    """Give each marked high a low carrier. All old references go to the carrier."""
    positions = [0]
    output = []
    for i, (p, q) in enumerate(row, 1):
        here = len(output) + 1
        if q and (selected is None or i in selected):
            output.extend(((positions[p], 0), (here, positions[q])))
        else:
            output.append((positions[p], positions[q]))
        positions.append(here)
    return tuple(output)


def compare_phi_omega(row: Row) -> int:
    """Return -1, 0 or 1 according to the rank versus phi_omega(0)."""
    validate(row)
    return finite_grades.compare(split_high_columns(row), expand)


def veblen_band(row: Row) -> str:
    """Bound the rank without constructing any standard representative."""
    validate(row)
    split = split_high_columns(row)
    grades, barrier = finite_grades.profile(split)
    if barrier:
        sign = "=" if finite_grades.compare(split, expand) == 0 else ">"
        return f"rank {sign} phi_omega(0)"
    grade = max(grades, default=0)
    if not grade:
        return "rank < epsilon_0"
    return f"phi_{grade}(0) <= rank < phi_{grade+1}(0)"


def normalize_through_phi_omega(row: Row) -> Row | None:
    """Return the standard representative through phi_omega(0), else None."""
    validate(row)
    split = split_high_columns(row)
    grades, barrier = finite_grades.profile(split)
    if barrier is None:
        return finite_grades.evaluate(split, grades, pointer_depths)
    if barrier[0] == len(split) and not finite_grades.profile(expand(split, 2))[1]:
        return finite_grades.LIMIT
    return None


def contract_high_columns(row: Row) -> Row:
    """Inverse of simultaneous splitting of private high leaves."""
    used = {a for col in row for a in col if a}
    positions = [0]
    output = []
    for i, (p, q) in enumerate(row, 1):
        if (q and p == i - 1 and q < p and not row[p - 1][1] and
                i not in used and not output[-1][1]):
            low, _ = output[-1]
            output[-1] = (low, positions[q])
        else:
            output.append((positions[p], positions[q]))
        positions.append(len(output))
    return tuple(output)


def _promote_repeated_high(row: Row) -> Row | None:
    """Repeated first occurrence can be absorbed into its low carrier."""
    for j in range(2, len(row)):
        b = j - 1
        p, q = row[j - 1]
        if not q or p != b or q >= b or row[b - 1][1]:
            continue
        tail = row[j:]
        # A nonempty closed body with all roots attached by low edges to j.
        low_body = (all(t >= j and (not h or h > j) for t, h in tail)
                    and all(not h for t, h in tail if t == j))
        # Or a single terminal high reconnecting at the initial single root.
        feedback = (tail == ((j, 1),) and
                    all(t for t, _ in row[1:j]))
        if low_body or feedback:
            return row[:b - 1] + ((row[b - 1][0], q),) + row[b:]
    return None


def _split_arithmetic(row: Row, solve) -> Row | None:
    """Recognize independent addition and low grafting to column 1."""
    for cut in range(1, len(row)):
        parents = {p for p, _ in row[cut:] if p <= cut}
        if parents != {0} and parents != {1}:
            continue
        if any(0 < q <= cut for _, q in row[cut:]):
            continue
        body = tuple((p - cut if p > cut else 0, q - cut if q else 0)
                     for p, q in row[cut:])
        left = _as_value(solve(row[:cut]))
        if left is None:
            continue
        right = _as_value(solve(body))
        if right is None:
            continue
        value = (ordinals.add(left, right) if parents == {0}
                 else ordinals.times_omega_power(left, right))
        return ordinals.write_standard(value)
    return None


def _root_boxes(row: Row, solve):
    """Replace a closed single-root interval. Exterior references may use its head."""
    for i, (parent, high) in enumerate(row):
        if high:
            continue
        for end in range(i + 2, len(row) + 1):
            p, q = row[end - 1]
            if p <= i or 0 < q <= i:
                break
            if (not i and end == len(row)) or any(
                    i + 1 < x <= end for pair in row[end:] for x in pair):
                continue
            body = ((0, 0),) + tuple((p - i, q - i if q else 0)
                                      for p, q in row[i + 1:end])
            normalized = solve(body)
            if isinstance(normalized, AtLeastSquare) or normalized.pointers == body:
                continue
            block = normalized.pointers
            shift = len(block) - (end - i)
            yield (row[:i] + ((parent, 0),) +
                   tuple((p + i, q + i if q else 0) for p, q in block[1:]) +
                   tuple((p + shift if p > end else p, q + shift if q > end else q)
                         for p, q in row[end:]))


def _anchored_veblen(row: Row, solve) -> Row | None:
    """Four-letter root action after an arbitrary solved single-root prefix."""
    for b in range(3, len(row) + 1):
        if not row[b - 2][0]:
            break
        if row[b - 1] not in ((1, 0), (1, 1)):
            continue
        relative = [(0, 0), row[b - 1]]
        for p, q in row[b:]:
            if 1 < p < b or (q and (q != 1 or p not in (1, b))):
                break
            relative.append((p - b + 2 if p >= b else p, q))
        else:
            state, remainder = two_ports.action(tuple(relative))
            if not state.grade and any(not p for p, _ in relative[1:]):
                continue
            before = _as_value(solve(row[:b - 1]))
            if before is None:
                continue
            principal, = before
            exponent = before if isinstance(principal, ordinals.Epsilon) else principal
            exponent = veblen.jumps(state.grade, state.count, exponent, pointer_depths)
            exponent = veblen.jumps(one.ONE, state.epsilon_tail, exponent, pointer_depths)
            value = ordinals.omega_power(ordinals.add(exponent, state.low_tail))
            return ordinals.write_standard(ordinals.add(value, remainder))
    return None


def detach_first(row: Row) -> Row | None:
    """Remove the first register when every incoming high instruction is direct."""
    high_letters = {i for i, pair in enumerate(row, 1) if pair == (1, 1)}
    if not row or any((q == 1 and p != 1) or q in high_letters for p, q in row):
        return None
    return tuple((max(0, p - 1), max(0, q - 1)) for p, q in row[1:])


def next_gamma(value):
    base = veblen.gamma_floor(value, pointer_depths)
    row = base.row if base is not None else ((0, 0),)
    h = len(row) + 1
    return lex_ceiling(row + ((1, 1), (h, 1), (h + 1, 1)))


def _weighted_veblen(row, solve):
    for b in range(2, len(row)):
        if not row[b - 1][0]:
            break
        if row[b - 1] not in ((1, 0), (1, 1)):
            continue
        critical = row[-2:] == ((b, 1), (len(row) - 1, 1)) and b <= len(row) - 2
        prefix = row[:-2] if critical else row
        parts = ports._partition(prefix, b + 1, lambda p, q: p in (1, b) and q in (0, 1),
                                 lambda part: _as_value(solve(part)))
        if parts is None:
            continue
        value = _as_value(solve(row[:b - 1]))
        if value is None:
            continue
        principal, = value
        initial = value if isinstance(principal, ordinals.Epsilon) else principal
        steps = [(row[i - 1][0] == b, bool(row[i - 1][1]), width) for i, width in parts]
        state = veblen.weighted_state(row[b - 1][1], steps, pointer_depths)
        if critical:
            return next_gamma(veblen.maximum(initial, *state))
        exponent = veblen.apply_weighted(initial, state, pointer_depths)
        return ordinals.write_standard(ordinals.omega_power(exponent))
    return None


def first_root_bounds(row: Row, solve):
    body = detach_first(row)
    if body is None:
        return None
    known = solve(body)
    if isinstance(known, AtLeastSquare):
        return None
    value = ordinals.read_standard(known.pointers, pointer_depths)
    if not value:
        return known.pointers, ((0, 0),)
    index = value[1:] if all(term == () for term in value) else value
    return known.pointers, epsilon_at(index)


def _small_standard_candidates(width: int):
    layer = [()]
    for size in range(1, width + 1):
        children = []
        for prefix in layer:
            for p in range(size):
                q = p
                while True:
                    row = prefix + ((p, q),)
                    if is_reachable(row):
                        children.append(row)
                        yield row
                    if not q:
                        break
                    q = prefix[q - 1][0]
        layer = children


@lru_cache(maxsize=8)
def _short_limits(width: int) -> tuple:
    return tuple(row for row in _small_standard_candidates(width)
                 if row[-1][0] and pointer_depths(row) > pointer_depths(SQUARE))


@lru_cache(maxsize=4096)
def _short_cover_solution(row: Row) -> Row | None:
    width = len(row)
    below = normalize_legacy(row[:-1])
    floor = pointer_depths(below.pointers) if not isinstance(below, AtLeastSquare) else ()
    for target in _short_limits(width):
        if pointer_depths(target) <= floor:
            continue
        if _cover_le(row, target) and _cover_le(target, row):
            return target
    return None


@lru_cache(maxsize=8192)
def _stream_profile(row: Row):
    root = row[-1][1] or row[-1][0]
    depth = [q for _, q in pointer_depths(row[:-1])]
    maximum = max(depth, default=0)
    repeat_level = max(depth[root - 1:], default=0)
    return (bool(row[-1][1]), tuple(float("inf") if level <= repeat_level
            else sum(q >= level for q in depth) for level in range(1, maximum + 1)))


def _stream_le(source: Row, target: Row) -> bool:
    a, qa = _stream_profile(source)
    b, qb = _stream_profile(target)
    if (a and not b) or len(qa) > len(qb) or any(x > y for x, y in zip(qa, qb)):
        return False
    return bool(cover.embeddings(source, target, True, state_limit=3500))


def _cover_le(source: Row, target: Row) -> bool:
    return bool(cover.embeddings(source, target, state_limit=3500) or _stream_le(source, target))


def certify_single_target(row: Row) -> Row | None:
    """Complete one-address method, including interleaved roots (see one-address.zh-CN.md)."""
    validate(row)
    return one_address.solve(row, pointer_depths)


def absorb_low_before_high(row: Row) -> Row:
    """On a single-root input, absorb (1,0) into its following (1,1).

    Low references to the deleted column move to that high column.
    No second-row reference may land on a deleted column. When both
    columns have incoming edges, only the terminal group case is allowed.
    """
    if any(not p for p, _ in row[1:]):
        return row
    targeted = {q for _, q in row if q}
    used = {v for pair in row for v in pair}
    drop = {j for j in range(2, len(row))
            if j not in targeted and row[j-1] == (1, 0) and row[j] == (1, 1)
            and (j not in used or j+1 not in used)}
    # A terminal return to b repeats the entire group at b. The other
    # columns of that group may refer outwards only to the first root.
    if not drop and row:
        j, q = row[-1]
        if (2 <= j < len(row)-1 and q in (0, 1)
                and row[j-1] == (1, 0) and row[j] == (1, 1)
                and all(v <= 1 or v > j for pair in row[j:-1] for v in pair)):
            drop.add(j)
    if not drop:
        return row
    output = []
    positions = [0]
    for i, (p, q) in enumerate(row, 1):
        positions.append(len(output)+1)
        if i not in drop:
            output.append((positions[p], positions[q]))
    return tuple(output)


def float_unused_anchor(row: Row) -> Row | None:
    """A, low b, K, (b,b) has the rank of A, K, (start K,0), (n-1,n-1).

    K must have no edge to b and must be able to expose b's instruction.
    See one-address.zh-CN.md, section 9.
    """
    if not row:
        return None
    b, q = row[-1]
    if (not b or b != q or b >= len(row)-1 or row[b-1][1]
            or any(b in pair for pair in row[b:-1])):
        return None
    parent = row[b-1][0]
    if parent:
        # Can a column of K lower along its first-parent path to (parent,0)?
        usable = [False]*(len(row)+1)
        usable[parent] = True
        for i in range(parent+1, len(row)):
            usable[i] = usable[row[i-1][0]]
        if not any(usable[b+1:-1]):
            return None
    middle = tuple((p - (p > b), h - (h > b)) for p, h in row[b:-1])
    end = len(row)-1
    return row[:b-1] + middle + ((b, 0), (end, end))


@lru_cache(maxsize=8192)
def _structural(row: Row) -> NormalForm | StandardAboveSquare | AtLeastSquare:
    if row and row[-1][1] > 1:
        validate(row)
        level = diagonal_after_local_highs(row)
        if level is not None:
            return StandardAboveSquare(level)
    if len({q for _, q in row if q}) == 1:
        small = normalize_below_square(row)
        if isinstance(small, NormalForm):
            return small
        answer = certify_single_target(row)
        assert answer is not None
        return StandardAboveSquare(answer)
    result = _previous_algorithms(row)
    if not isinstance(result, AtLeastSquare):
        return result
    finite = normalize_through_phi_omega(row)
    if finite is not None:
        return StandardAboveSquare(finite)
    absorbed = absorb_low_before_high(row)
    if len(absorbed) < len(row):
        previous = normalize_legacy(absorbed)
        if not isinstance(previous, AtLeastSquare):
            return StandardAboveSquare(previous.pointers)
    floated = float_unused_anchor(row)
    if floated is not None:
        # Both calls only use earlier algorithms, so a rewrite cannot re-enter
        # this same-width case via another normalization rule.
        for transformed in (floated, _promote_repeated_high(floated)):
            if transformed is not None:
                candidate = _previous_algorithms(transformed)
                if not isinstance(candidate, AtLeastSquare):
                    return StandardAboveSquare(candidate.pointers)
    at_level = diagonal_onset(row)
    if at_level is not None:
        return StandardAboveSquare(at_level)
    narrow = normalize_two_ports(row)
    if narrow is not None:
        return StandardAboveSquare(narrow)
    nested = normalize_colored_gate(row)
    if nested is not None:
        return StandardAboveSquare(nested)
    mixed_blocks = address_blocks.solve(row, (next_epsilon, epsilon_at, epsilon_index, pointer_depths))
    if mixed_blocks is not None:
        return StandardAboveSquare(mixed_blocks)
    returned = normalize_last_root_return(row)
    if returned is not None:
        return StandardAboveSquare(returned)
    mixed = colored_gate.one_return(row, next_epsilon, epsilon_at, epsilon_index,
                                    pointer_depths, ZETA_ZERO)
    if mixed is not None:
        return StandardAboveSquare(mixed)
    shorter = fold_low_period(prune_unused_roots(row))
    if len(shorter) < len(row):
        reduced = normalize_legacy(shorter)
        if not isinstance(reduced, AtLeastSquare):
            return StandardAboveSquare(reduced.pointers)
    contracted = contract_high_columns(row)
    if len(contracted) < len(row):
        reduced = normalize_legacy(contracted)
        if not isinstance(reduced, AtLeastSquare):
            return StandardAboveSquare(reduced.pointers)
    promoted = _promote_repeated_high(row)
    if promoted is not None:
        # At fixed width promotion strictly increases the number of high columns.
        reduced = _structural(promoted)
        if not isinstance(reduced, AtLeastSquare):
            return StandardAboveSquare(reduced.pointers)
    end = len(row)
    while end and row[end - 1] == (0, 0):
        end -= 1
    if end < len(row):
        core = normalize_legacy(row[:end])
        if not isinstance(core, AtLeastSquare):
            return StandardAboveSquare(core.pointers + row[end:])
    if row[-1] == (1, 1) and all(p for p, _ in row[1:-1]):
        before = _as_value(normalize_legacy(row[:-1]))
        if before is not None:
            return StandardAboveSquare(next_epsilon(before))
    group = _high_group(row, normalize_legacy)
    if group is not None:
        return StandardAboveSquare(group)
    anchored = _anchored_veblen(row, normalize_legacy)
    if anchored is not None:
        return StandardAboveSquare(anchored)
    split = _split_arithmetic(row, normalize_legacy)
    if split is not None:
        return StandardAboveSquare(split)
    grouped = _port_arithmetic(row, normalize_legacy)
    if grouped is not None:
        return StandardAboveSquare(grouped)
    weighted = ports.diagonal_boxes(row, lambda part: _as_value(normalize_legacy(part)),
                                    (next_epsilon, epsilon_at, epsilon_index, pointer_depths))
    if weighted is not None:
        return StandardAboveSquare(ordinals.write_standard(weighted))
    stacked = _weighted_veblen(row, normalize_legacy)
    if stacked is not None:
        return StandardAboveSquare(stacked)
    actions = root_actions.solve(row, lambda part: _as_value(normalize_legacy(part)), pointer_depths)
    if actions is not None:
        return StandardAboveSquare(actions)
    bounds = first_root_bounds(row, normalize_legacy)
    if bounds is not None and bounds[0] == bounds[1]:
        return StandardAboveSquare(bounds[0])
    old_key = (len(row), -sum(q > 0 for _, q in row), row)
    for option in _root_boxes(row, normalize_legacy):
        if is_reachable(option):
            return StandardAboveSquare(option)
        if (len(option), -sum(q > 0 for _, q in option), option) < old_key:
            reduced = normalize_legacy(option) if len(option) < len(row) else _structural(option)
            if not isinstance(reduced, AtLeastSquare):
                return StandardAboveSquare(reduced.pointers)
    if end == len(row) and end <= 5:
        target = _short_cover_solution(row)
        if target is not None:
            return StandardAboveSquare(target)
    return result


def _mask(row: Row) -> int:
    """Pair of strict ancestor relations on the ordered columns, as one bit set."""
    low, high = [0], [0]
    width = len(row) + 1
    value = 0
    for p, q in row:
        low.append(low[p] | 1 << p if p else 0)
        high.append(high[q] | 1 << q if q else 0)
        value = (value << (2 * width)) | (low[-1] << width) | high[-1]
    return value


def project(row: Row, keep) -> Row:
    positions = {0: 0}
    positions.update((old, new) for new, old in enumerate(keep, 1))
    result = []
    for old in keep:
        p, q = row[old - 1]
        while p not in positions:
            p = row[p - 1][0]
        while q not in positions:
            q = row[q - 1][1]
        result.append((positions[p], positions[q]))
    return tuple(result)


def _tables(width, row=()):
    if len(row) == width:
        yield row
        return
    for p in range(len(row) + 1):
        q = p
        while True:
            yield from _tables(width, row + ((p, q),))
            if not q:
                break
            q = row[q - 1][0]


@lru_cache(maxsize=2)
def _short_library(width):
    result = []
    for row in _tables(width):
        known = (StandardAboveSquare(INTERLEAVED_U_STANDARD)
                 if row == INTERLEAVED_U else _structural(row))
        if not isinstance(known, AtLeastSquare):
            result.append((row, _mask(row), pointer_depths(known.pointers), known.pointers,
                           *_lowering_masks(row)))
    return result


def _lowering_masks(row):
    """Bit inclusion is the same-position instance of lowering_embeddings."""
    n = len(row)+1
    pairs = n*n
    ancestor = [1]
    reductions = [1]
    need = have = 0
    referenced = {q for _, q in row if q}
    for i, (p, q) in enumerate(row, 1):
        ancestor.append(ancestor[q] | 1 << i)
        reductions.append(reductions[p] | (ancestor[q] << (p*n)))
        start = i*(pairs+n)
        have |= (reductions[-1] | (ancestor[q] << pairs)) << start
        need |= 1 << (start+p*n+q)
        if i in referenced:
            need |= 1 << (start+pairs+q)
    return need, have


def _sandwich(row):
    library = _short_library(len(row))
    mask = _mask(row)
    need, have = _lowering_masks(row)
    lower = [s for _, m, _, s, r, _ in library if m & mask == m or r & have == r]
    for keep in combinations(range(1, len(row) + 1), len(row) - 1):
        known = normalize_legacy(project(row, keep))
        if not isinstance(known, AtLeastSquare):
            lower.append(known.pointers)
    lower = max(lower, key=pointer_depths)
    upper = min((s for _, m, _, s, _, h in library
                 if m & mask == mask or need & h == need), key=pointer_depths)
    if lower == upper:
        return lower
    lo, hi = pointer_depths(lower), pointer_depths(upper)
    # A different presentation of either boundary can certify equality.
    for raw, _, order, _, _, _ in library:
        if raw[-1][0] and order == lo and (_stream_le(row, raw) or
                cover.lowering_embeddings(row, raw, True, 1200)):
            return lower
        if raw[-1][0] and order == hi and (_stream_le(raw, row) or
                cover.lowering_embeddings(raw, row, True, 1200)):
            return upper
    if cover.two_step_cover(row, lower):
        return lower
    if cover.two_step_cover(upper, row):
        return upper
    return None


@lru_cache(maxsize=8192)
def normalize_legacy(row: Row) -> NormalForm | StandardAboveSquare | AtLeastSquare:
    """Earlier partial methods, kept separate for differential testing."""
    if row == INTERLEAVED_U:
        return StandardAboveSquare(INTERLEAVED_U_STANDARD)
    if row == INTERLEAVED_U_FIRST:
        return StandardAboveSquare(((0, 0), (1, 1), (2, 2)))
    if row == INTERLEAVED_V:
        return StandardAboveSquare(INTERLEAVED_V_STANDARD)
    if len(row) == 6 and row[-1][0] and cover.embeddings(INTERLEAVED_V, row):
        if cover.lowering_embeddings(row, INTERLEAVED_V_STANDARD, True, 1200):
            return StandardAboveSquare(INTERLEAVED_V_STANDARD)
    result = _structural(row)
    if isinstance(result, AtLeastSquare) and len(row) == 5:
        target = _sandwich(row)
        if target is not None:
            return StandardAboveSquare(target)
    return result


def rank(row: Row, *, verify=False):
    """Return the finite ordinal code. Even enormous outputs can be compared."""
    row = tuple(tuple(c) for c in row)
    validate(row)
    if not verify:
        standard = notation.read_standard(row)
        if standard is not None:
            return standard
    return tower.evaluate(split_high_columns(row), verify=verify)


def compact_rank(row: Row, *, verify=False) -> templates.CompactRank:
    """Keep level changes as short vectors. See tower-dag.zh-CN.md."""
    row = tuple(tuple(c) for c in row)
    validate(row)
    if not verify:
        standard = notation.read_standard(row)
        if standard is not None:
            return templates.CompactRank(templates.from_plain(standard))
    value = tower.evaluate(split_high_columns(row), verify=verify, algebra=templates)
    return templates.CompactRank(value)


def normalize(row: Row, *, verify=False) -> Row:
    """Return the unique standard two-row table of the same expansion rank."""
    value = rank(row, verify=verify)
    out = notation.encode(value)
    if verify and notation.read_standard(out) != value:
        raise AssertionError("Standard form failed the ordinal round trip.")
    return out


def compare_rank(left: Row, right: Row) -> int:
    """Compare ranks without printing either potentially large standard form."""
    return compact_rank(left).compare(compact_rank(right))


def standard_width(row: Row) -> int:
    """Number of columns in the standard form, computed on the shared tree."""
    return compact_rank(row).width


def standard_column(row: Row, index: int) -> tuple[int, int]:
    """One column of the standard form. Positions start at 1."""
    return compact_rank(row).column(index)


def response_bound(target: Row) -> int:
    """One legal response on any table of strictly greater rank."""
    return max(0, compact_rank(target).width - 1)


def least_response(row: Row, target: Row) -> int | None:
    """Least k with rank(row[k]) >= rank(target), or None if impossible.

    The tests below evaluate real expanded tables. For targets whose width
    may be huge, response_bound alone does not materialize any expansion.
    """
    row = tuple(tuple(c) for c in row)
    goal = compact_rank(target)
    if compact_rank(row).compare(goal) <= 0:
        return None
    stop = max(0, goal.width - 1)

    def reaches(k):
        return compact_rank(expand(row, k)).compare(goal) >= 0

    if reaches(0):
        return 0
    lo = 0
    while lo < stop:
        hi = min(stop, max(1, 2*lo))
        if reaches(hi):
            break
        lo = hi
    else:
        raise AssertionError("The uniform response bound failed.")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if reaches(mid):
            hi = mid
        else:
            lo = mid
    return hi


@lru_cache(maxsize=8192)
def normalize_known(row: Row) -> NormalForm | StandardAboveSquare:
    """Compatibility API. The old partial implementation is normalize_legacy."""
    small = normalize_below_square(row)
    if isinstance(small, NormalForm):
        return small
    return StandardAboveSquare(normalize(row))


def _pair(col: str) -> tuple[int, int]:
    col = col.removeprefix("(").removesuffix(")").replace("，", ",")
    parts = col.split(",") if "," in col else list(col)
    if len(parts) != 2 or not all(s.isdecimal() for s in parts):
        raise ValueError(f"Expected p,q or two digits, got {col!r}.")
    return int(parts[0]), int(parts[1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    how = parser.add_mutually_exclusive_group()
    how.add_argument("--band", action="store_true",
                     help="only compare with a finite Veblen range or phi_omega(0)")
    how.add_argument("--width", action="store_true",
                     help="only give the number of standard columns")
    how.add_argument("--column", type=int, metavar="N",
                     help="only give the N-th standard column, starting at 1")
    how.add_argument("--response-bound", action="store_true",
                     help="a sufficient index on any strictly larger table")
    how.add_argument("--respond-to", metavar="TABLE",
                     help="least expansion index reaching the quoted table")
    how.add_argument("--ordinal", action="store_true",
                     help="only give the E_i ordinal expression")
    how.add_argument("--pairs", action="store_true",
                     help="only print standard parent pairs, separated by spaces")
    parser.add_argument("--verify", action="store_true",
                        help="force the full scan and check parameter bounds")
    parser.add_argument("columns", nargs="*", help="one p,q pair or two digits per column")
    args = parser.parse_args()
    try:
        row = tuple(_pair(col) for arg in args.columns for col in arg.split())
        if args.band:
            print(veblen_band(row))
        elif args.respond_to is not None:
            goal = tuple(_pair(c) for c in args.respond_to.split())
            index = least_response(row, goal)
            print(index if index is not None else "unreachable")
        elif args.response_bound or args.width or args.column is not None:
            packed = compact_rank(row, verify=args.verify)
            if args.response_bound:
                print(max(0, packed.width - 1))
            elif args.width:
                print(packed.width)
            elif 1 <= args.column <= packed.width:
                print(*packed.column(args.column), sep=",")
            else:
                parser.error("The column index is outside the standard form.")
        else:
            value = rank(row, verify=args.verify)
            if args.ordinal:
                print(notation.show(value))
            elif args.pairs:
                print(" ".join(f"{p},{q}" for p, q in notation.columns(value)))
            else:
                out = notation.encode(value)
                if args.verify and notation.read_standard(out) != value:
                    raise AssertionError("Standard form failed the ordinal round trip.")
                if out in KNOWN_NAMES:
                    print("rank =", KNOWN_NAMES[out])
                elif pointer_depths(out) < pointer_depths(SQUARE):
                    result = normalize_below_square(row)
                    print("epsilon_0 coefficient:", one.display(result.coefficient))
                    print("remainder:", one.display(result.remainder))
                else:
                    print("rank > epsilon_0^2")
                print("standard parent pairs:", list(out))
    except ValueError as error:
        parser.error(str(error))
