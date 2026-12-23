"""Independent numeric BM4 checks and exhaustive short parent tables."""

from functools import cache

from normalize import (
    AtLeastSquare, EPSILON_AT_EPSILON_ZERO, GATE, ROOT_LOW, ZETA_ZERO,
    NormalForm, StandardAboveSquare, component_start, expand,
    compare_with_square, normalize_below_square, normalize_known, one,
    normalize_at_first_root, normalize_repeated_atom, normalize_root_children,
    prune_unused_roots, recurring_root_letters,
    root_word, root_word_counts, validate,
)


SQUARE = ((0, 0), (1, 1), (1, 0), (3, 3))


def tables(size, row=()):
    if len(row) == size:
        yield row
        return
    for low in range(len(row) + 1):
        yield from tables(size, row + ((low, 0),))
        high = low
        while high:
            yield from tables(size, row + ((low, high),))
            high = row[high - 1][0]


def heights(row):
    result = [(-1, -1)]
    for p, q in row:
        result.append((result[p][0] + 1, result[q][1] + 1))
    return tuple(result[1:])


def parents(matrix):
    result = []
    for i, (a, b) in enumerate(matrix):
        p = i
        while p and matrix[p - 1][0] >= a:
            p -= 1
        q = p
        while q and matrix[q - 1][1] >= b:
            q = result[q - 1][0]
        result.append((p, q))
    return tuple(result)


def numeric_expand(matrix, k):
    if k == 0 or matrix[-1] == (0, 0):
        return matrix[:-1]
    links = parents(matrix)
    p, q = links[-1]
    root = q or p
    block = matrix[root - 1 : -1]
    if not q:
        return matrix[:-1] + block * k
    delta = matrix[-1][0] - matrix[root - 1][0]
    increments = []
    for i in range(root, len(matrix)):
        j = i
        while j > root:
            j = links[j - 1][0]
        increments.append(delta if j == root else 0)
    return matrix[:-1] + tuple(
        (a + copy * extra, b)
        for copy in range(1, k + 1)
        for (a, b), extra in zip(block, increments)
    )


@cache
def reachable(target):
    if not target:
        return True
    state = tuple((i, i) for i in range(len(target)))
    while state != target:
        if state < target:
            return False
        for k in range(len(target) + 2):
            child = numeric_expand(state, k)
            if child >= target:
                assert child < state
                state = child
                break
        else:
            return False
    return True


def test():
    e = ((0, 0), (1, 1))
    assert normalize_below_square(((0, 0), (0, 0), (1, 1))).pointers == e
    assert normalize_below_square(e + ((1, 0),)).coefficient == (one.ONE,)
    assert isinstance(normalize_below_square(SQUARE), AtLeastSquare)
    cutoff = heights(SQUARE)
    assert reachable(cutoff)
    high_standard = e + ((2, 0),)
    w = ((0, 0), (0, 0), (1, 1), (2, 2))
    diagonal = ((0, 0), (1, 1), (2, 2))
    cap = EPSILON_AT_EPSILON_ZERO
    assert numeric_expand(numeric_expand(heights(diagonal), 1), 1) == heights(cap)
    assert normalize_known(w).pointers == cap
    assert normalize_known(((0, 0), (0, 0), (1, 1), (2, 0), (4, 2))).pointers == cap
    crossing = ((0, 0), (1, 0), (1, 1), (2, 1))
    assert normalize_known(expand(crossing, 1)).pointers == cap
    assert normalize_known(crossing).pointers == ZETA_ZERO
    assert numeric_expand(heights(diagonal), 1) == heights(ZETA_ZERO)
    assert normalize_known(((0, 0), (1, 1), (1, 0), (3, 1))).pointers == e + ((1, 1),)
    for m in range(2, 13):
        atom = tuple((i, i) for i in range(m))
        second = ((0, 0),) + tuple((i + m, i + m) for i in range(1, m))
        crossed = atom + second + ((1, 0), (m + 1, 0))
        expected = atom + ((1, 0), (m + 1, 0))
        assert normalize_repeated_atom(crossed) == expected
        assert normalize_known(crossed).pointers == expected and reachable(heights(expected))
    tower = one.ONE
    for k in range(6):
        raw = expand(w, k)
        g = one.ONE if k == 0 else one.add(tower, one.ONE)
        assert root_word_counts(root_word(raw)) == (g, (), ())
        if k:
            value = heights(normalize_at_first_root(raw))
            assert numeric_expand(heights(cap), k - 1) < value < numeric_expand(heights(cap), k)
        tower = (tower,)
    for padding in range(1, 5):
        for highs in range(1, 5):
            # Removing padding and folding the repeated high column have
            # different justifications. Together they give the same standard.
            row = ((0, 0),) * (padding + 1) + ((1, 1),) * highs + ((2, 0),)
            assert normalize_known(row) == StandardAboveSquare(high_standard)
            for k in range(3):
                assert prune_unused_roots(expand(row, k)) == e[:1] + ((1, 1),) * (highs * (k + 1))
    totals = [0, 0, 0]
    standard_inputs = comparisons = direct_witnesses = known_above = reduced_above = equal = 0
    root_cases = root_child_checks = limit_cases = return_cases = return_children = 0
    for size in range(7):
        for row in tables(size):
            result = normalize_below_square(row)
            small = isinstance(result, NormalForm)
            comparison = compare_with_square(row)
            assert (comparison < 0) == small
            if comparison == 0:
                equal += 1
                assert normalize_known(row).pointers == SQUARE
                assert all(isinstance(normalize_below_square(expand(row, k)), NormalForm)
                           for k in (0, 1, 2, 4, 7))
            if small:
                totals[0] += 1
                canonical = result.pointers
                assert normalize_below_square(canonical) == result
                matrix = heights(canonical)
                assert parents(matrix) == canonical and matrix < cutoff and reachable(matrix)
                if not any(q for _, q in row):
                    assert result.coefficient == ()
                    assert result.remainder == one.ordinal_value(tuple(p for p, _ in row))
                assert normalize_below_square(prune_unused_roots(row)) == result
            else:
                interior = result.reason == "later pointer enters a block interior"
                totals[2 if interior else 1] += 1
                if interior:
                    j = result.column
                    low = row[j - 1][0]
                    h = result.earlier_high
                    child = expand(row[:j], 1)
                    copy = h + j - low
                    assert child[copy - 1][1] and component_start(child, copy) <= h < copy
                    direct_witnesses += 1
                candidate = prune_unused_roots(row)
                assert isinstance(normalize_below_square(candidate), AtLeastSquare)
                known = normalize_known(row)
                if isinstance(known, StandardAboveSquare):
                    known_above += 1
                    reduced_above += known.pointers != row
                    candidate_heights = heights(known.pointers)
                    assert candidate_heights >= cutoff and parents(candidate_heights) == known.pointers
                    assert reachable(candidate_heights)
            root_form = normalize_at_first_root(row)
            if root_form is not None:
                root_cases += 1
                reference = normalize_known(row)
                assert not isinstance(reference, AtLeastSquare)
                assert root_form == reference.pointers
                root_matrix = heights(root_form)
                assert parents(root_matrix) == root_form and reachable(root_matrix)
                if size and size <= 5:
                    for k in range(3):
                        child = normalize_known(expand(row, k))
                        if not isinstance(child, AtLeastSquare):
                            assert heights(child.pointers) < root_matrix
                            root_child_checks += 1
            if (root_form is not None and row and row[-1][1] > 1 and
                    any(q for _, q in row[:-1])):
                limit_cases += 1
                r = row[-1][1]
                expected = recurring_root_letters(row[:-1], r)
                old = one.counts(root_word(row[:-1]))
                for k in (1, 2, 3):
                    new = one.counts(root_word(expand(row, k)))
                    observed = tuple(one.compare(new.get(c, ()), old.get(c, ())) > 0
                                     for c in (GATE, ROOT_LOW))
                    assert expected == observed
            returning = normalize_root_children(row)
            if returning is not None:
                return_cases += 1
                assert normalize_known(row).pointers == returning
                matrix = heights(returning)
                assert reachable(matrix) and parents(matrix) == returning
                if size <= 5:
                    for k in range(3):
                        child = normalize_known(expand(row, k))
                        if not isinstance(child, AtLeastSquare):
                            assert heights(child.pointers) < matrix
                            return_children += 1
            matrix = heights(row)
            if parents(matrix) == row and reachable(matrix):
                standard_inputs += 1
                assert (matrix < cutoff) == small, (row, result)
                assert comparison == (matrix > cutoff) - (matrix < cutoff)
                if small:
                    assert result.pointers == row
                else:
                    assert normalize_known(row) == StandardAboveSquare(row)
                if row:
                    for k in range(3):
                        assert parents(numeric_expand(matrix, k)) == expand(row, k)
            if 0 < size <= 5:
                previous = None
                for k in range(3):
                    child = expand(row, k)
                    validate(child)
                    candidate = normalize_below_square(child)
                    if small:
                        assert isinstance(candidate, NormalForm)
                        value = candidate.coefficient, candidate.remainder
                        assert value < (result.coefficient, result.remainder)
                        if row[-1][0] and previous is not None:
                            assert previous < value
                        previous = value
                    comparisons += 1
    print(f"Tables including empty: {sum(totals)}; below cutoff: {totals[0]}")
    print(f"Shared-component certificates: {totals[1]}; interior-entry certificates: {totals[2]}")
    print(f"{standard_inputs} reachable inputs independently classified by numeric BM4")
    print(f"{comparisons} direct child checks; {direct_witnesses} interior-entry witnesses expanded")
    print(f"{known_above} exact outputs at or above the cutoff, including {reduced_above} changed inputs")
    print(f"{equal} inputs have rank exactly epsilon_0^2")
    print(f"{root_cases} inputs in the first-root formulas; {root_child_checks} checked child inequalities")
    print(f"{limit_cases} terminal high cases checked for recurring letters; {totals[0] + known_above} total exact outputs")
    print(f"{return_cases} root-return inputs; {return_children} checked child inequalities")


if __name__ == "__main__":
    test()
