"""Polynomial-size normalization for preorder forests with diagonal highs at low parents.

An ordinal is a tuple of principal terms ("w", exponent) or ("e", epsilon index).
The normal output is a DAG of ordered forests. Pointers are assigned at read time.
"""

from __future__ import annotations

from dataclasses import dataclass

ONE = (("w", ()),)


def degree(item):
    return (item,) if item[0] == "e" else item[1]


def compare(x, y):
    stack = [(x, y, 0)]
    while stack:
        a, b, k = stack.pop()
        if a is b:
            continue
        if k == min(len(a), len(b)):
            if len(a) != len(b):
                return 1 if len(a) > len(b) else -1
            continue
        stack.append((a, b, k + 1))
        u, v = a[k], b[k]
        if u[0] == v[0]:
            stack.append((u[1], v[1], 0))
        else:
            stack.append((degree(u), degree(v), 0))
    return 0


def add(x, y):
    if not y:
        return x
    k = len(x)
    while k and compare(x[k-1:k], y[:1]) < 0:
        k -= 1
    return x[:k] + y


def power(x):
    return x if len(x) == 1 and x[0][0] == "e" else (("w", x),)


def largest(x):
    while x:
        if x[0][0] == "e":
            return x[0]
        x = x[0][1]
    return None


def value(row):
    """Reject inputs outside the stated fragment. Node 0 is the virtual forest root."""
    children = [[] for _ in range(len(row) + 1)]
    path = [0]
    for i, (p, q) in enumerate(row, 1):
        while path and path[-1] != p:
            path.pop()
        if not path or (q and (q != p or row[p-1][1])):
            raise ValueError(f"outside the planar diagonal fragment at column {i}")
        children[p].append(i)
        path.append(i)
    values = [()] * len(children)
    for i in range(len(row), -1, -1):
        # For a high node store only its detached low child forest.
        forest = i == 0 or row[i-1][1] != 0
        x = () if forest else ONE
        for c in children[i]:
            y = values[c]
            if forest:
                x = add(x, y)
            elif row[c-1][1] == 0:
                x = power(add(degree(x[0]), y))
            else:
                e = largest(x)
                index = add(e[1], power(y)) if e else (power(y) if y else ())
                x = (("e", index),)
        values[i] = x
    return values[0]


@dataclass(eq=False, frozen=True, slots=True)
class Tree:
    high: bool
    children: tuple[Tree, ...]
    width: int


def tree(high, children):
    return Tree(high, children, 1 + sum(x.width for x in children))


@dataclass(frozen=True)
class Compressed:
    roots: tuple[Tree, ...]

    @property
    def width(self):
        return sum(t.width for t in self.roots)

    def column(self, index):
        """Read the actual pair of pointers at one 1-based position."""
        if index < 1 or index > self.width:
            raise IndexError(index)
        parent, start, nodes = 0, 1, self.roots
        while nodes:
            for t in nodes:
                if start == index:
                    return parent, parent if t.high else 0
                if index < start + t.width:
                    parent, start, nodes = start, start + 1, t.children
                    break
                start += t.width
        raise AssertionError("inconsistent width")

    def columns(self):
        stack = [(0, t) for t in reversed(self.roots)]
        i = 0
        while stack:
            parent, t = stack.pop()
            i += 1
            yield parent, parent if t.high else 0
            stack.extend((i, c) for c in reversed(t.children))


def normalize(row) -> Compressed:
    ordinal = value(row)
    # All items remain live through ordinal. Use their identities to avoid
    # recursive tuple hashes and repeated traversal of deeply nested indices.
    built = {}

    def forest(x):
        return tuple(built[id(item)] for item in x)

    todo = [(item, False) for item in ordinal]
    while todo:
        item, ready = todo.pop()
        if id(item) in built:
            continue
        tag, arg = item
        if not ready:
            todo.append((item, True))
            todo.extend((child, False) for child in arg)
            continue
        if tag == "e":
            # Infinite indices use their CNF directly. Finite n uses n+1 high leaves.
            groups = tuple(tree(True, forest(degree(u))) for u in arg)
            if not arg or arg[0] == ONE[0]:
                groups += (tree(True, ()),)
            built[id(item)] = tree(False, groups)
        else:
            e = largest(arg)
            if e is None:
                built[id(item)] = tree(False, forest(arg))
            else:
                suffix = arg[1:] if arg[0] is e else arg
                built[id(item)] = tree(False, built[id(e)].children + forest(suffix))
    return Compressed(forest(ordinal))
