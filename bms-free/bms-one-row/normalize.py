"""Normalize one-row BMS with explicit 1-based parent pointers (0 = no parent)."""

from __future__ import annotations

import argparse
from dataclasses import dataclass


# A hereditary Cantor normal form is the descending tuple of its exponents,
# repeated according to their finite coefficients. Tuple order is ordinal order.
Ordinal = tuple
ZERO = ()
ONE = (ZERO,)
UNIT = 0


def compare(left: Ordinal, right: Ordinal) -> int:
    # Lexicographic comparison of hereditary CNF, including deeply nested terms.
    pending = [(left, right, 0)]
    while pending:
        left, right, index = pending.pop()
        if left is right:
            continue
        end = min(len(left), len(right))
        while index < end and left[index] is right[index]:
            index += 1
        if index < end:
            pending.append((left, right, index + 1))
            pending.append((left[index], right[index], 0))
        elif len(left) != len(right):
            return 1 if len(left) > len(right) else -1
    return 0


def add(left: Ordinal, right: Ordinal) -> Ordinal:
    if not right:
        return left
    end = len(left)
    while end and compare(left[end - 1], right[0]) < 0:
        end -= 1
    return left[:end] + right


def times_omega_power(value: Ordinal, degree: Ordinal) -> Ordinal:
    """value * omega**degree, for degree > 0."""
    return (add(value[0], degree),) if value else ZERO


@dataclass(frozen=True, eq=False, slots=True)
class Join:
    left: Word
    right: Word
    counts: dict[int, Ordinal]


@dataclass(frozen=True, eq=False, slots=True)
class Power:
    base: Word
    degree: Ordinal  # The repetition count is omega**degree.
    counts: dict[int, Ordinal]


Word = int | Join | Power | None


def counts(word: Word) -> dict[int, Ordinal]:
    if word is None:
        return {}
    if isinstance(word, int):
        return {word: ONE}
    return word.counts


def join(left: Word, right: Word) -> Word:
    if left is None:
        return right
    if right is None:
        return left
    if isinstance(right, Power) and left is right.base:
        return right  # 1 + omega**degree = omega**degree
    combined = counts(left).copy()
    for token, amount in counts(right).items():
        combined[token] = add(combined.get(token, ZERO), amount)
    return Join(left, right, combined)


def repeat(word: Word, degree: Ordinal) -> Word:
    if word is None:
        return None
    if isinstance(word, Power):
        degree = add(word.degree, degree)
        word = word.base
    repeated = {token: times_omega_power(amount, degree) for token, amount in counts(word).items()}
    return Power(word, degree, repeated)


def scan(word: Word, marker: int) -> Word:
    prefix = None
    # A queued ordinal applies a repetition after the preceding body is read.
    pending: list[Word | Ordinal] = [word]
    while pending:
        part = pending.pop()
        if isinstance(part, tuple):
            prefix = repeat(prefix, part)
        elif marker not in counts(part):
            prefix = join(prefix, part)
        elif isinstance(part, int):
            prefix = repeat(prefix, ONE)
        elif isinstance(part, Join):
            pending.extend((part.right, part.left))
        else:
            # If the body contains c markers, one pass retains omega**c
            # copies of its input. Queue the power for all repetitions.
            degree = times_omega_power(counts(part.base)[marker], part.degree)
            pending.extend((degree, part.base))
    return prefix


def ordinal_value(parents) -> Ordinal:
    """Compute the expansion rank of an arbitrary legal finite pointer row."""
    parents = tuple(parents)
    for column, parent in enumerate(parents, 1):
        if type(parent) is not int or not 0 <= parent < column:
            raise ValueError(f"Column {column} requires an integer in [0, {column}).")
    return counts(coloured_word(parents)).get(UNIT, ZERO)


def coloured_word(tokens) -> Word:
    """Eliminate positive parent pointers, keeping nonpositive atom labels."""
    word = None
    for column in range(len(tokens), 0, -1):
        word = join(tokens[column - 1], word)
        if column in counts(word):
            word = scan(word, column)
    return word


def standard_pointers(ordinal: Ordinal) -> tuple[int, ...]:
    result = []
    stack = [(0, iter(ordinal))]
    while stack:
        parent, children = stack[-1]
        exponent = next(children, None)
        if exponent is None:
            stack.pop()
        else:
            result.append(parent)
            if exponent:
                stack.append((len(result), iter(exponent)))
    return tuple(result)


def normalize(parents) -> tuple[int, ...]:
    return standard_pointers(ordinal_value(parents))


def display(ordinal: Ordinal) -> str:
    fragments = []
    pending = [ordinal]
    while pending:
        current = pending.pop()
        if isinstance(current, str):
            fragments.append(current)
            continue
        if not current:
            fragments.append("0")
            continue
        parts = []
        start = 0
        while start < len(current):
            exponent = current[start]
            end = start + 1
            while end < len(current) and compare(exponent, current[end]) == 0:
                end += 1
            if start:
                parts.append(" + ")
            if not exponent:
                parts.append(str(end - start))
            else:
                if exponent == ONE:
                    parts.append("omega")
                else:
                    parts.extend(("omega^(", exponent, ")"))
                if end - start > 1:
                    parts.append(f"*{end - start}")
            start = end
        pending.extend(reversed(parts))
    return "".join(fragments)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parents", type=int, nargs="*", help="space-separated parent columns")
    args = parser.parse_args()
    try:
        value = ordinal_value(args.parents)
    except ValueError as error:
        parser.error(str(error))
    print("Ordinal:", display(value))
    print("Standard parents:", list(standard_pointers(value)))
