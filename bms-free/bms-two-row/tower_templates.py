"""Share a monomial across all its changes of regular levels.

See tower-dag.zh-CN.md. The template contains an edge description, not a
concrete tree for each possible renaming. Only a term's path-minimum levels
are stored at its root. No operation has to expand a wide normal form.
"""

from dataclasses import dataclass
from functools import lru_cache
from importlib import import_module
from pathlib import Path
import sys
from weakref import WeakValueDictionary

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
o = import_module("bms-two-row.tower_ordinals")
ZERO, POWER = o.ZERO, o.POWER


class _Template:
    __slots__ = ("power", "edges", "width", "base_width", "__weakref__")

    def __init__(self, power, edges):
        self.power = power
        self.edges = edges
        count = sum(sub.width for sub, refs in edges)
        if not power:
            self.width = self.base_width = 1 + count
        elif not edges:
            self.width = self.base_width = 1
        else:
            first = edges[0][0]
            # In w^a, omit the first term of a exactly when it is an
            # epsilon atom. Its printed width then already pays for the base.
            self.base_width = first.base_width
            self.width = count + (first.base_width if first.power else 0)


class _View:
    __slots__ = ("template", "levels", "kind", "level", "__weakref__")

    def __init__(self, template, levels):
        self.template = template
        self.levels = levels
        self.level = levels[-1]
        self.kind = POWER if template.power else self.level

    @property
    @lru_cache(maxsize=8192)
    def body(self):
        levels, top = self.levels, self.level
        return tuple(_view(sub, tuple(levels[~r] if r < 0 else top+r for r in refs))
                     for sub, refs in self.template.edges)

    @property
    @lru_cache(maxsize=8192)
    def floor(self):
        p = self
        while p.kind == POWER:
            if not p.template.edges:
                return ZERO
            p = p.body[0]
        return (p,)


_templates = WeakValueDictionary()
_views = WeakValueDictionary()


def _view(template, levels):
    key = template, levels
    v = _views.get(key)
    if v is None:
        v = _views.setdefault(key, _View(template, levels))
    return v


def _term(kind, body):
    b = o.level(body) if kind == POWER else kind
    levels = tuple(sorted({b} | {r for p in body for r in p.levels if r < b}))
    positions = {r: ~i for i, r in enumerate(levels)}
    # Negative references select an exact smaller level. Nonnegative ones
    # are offsets from the parent. Both survive every valid relocation.
    edges = tuple((p.template, tuple(positions[r] if r < b else r-b
                                     for r in p.levels)) for p in body)
    key = kind == POWER, edges
    template = _templates.get(key)
    if template is None:
        template = _templates.setdefault(key, _Template(*key))
    return _view(template, levels)


ONE = (_term(POWER, ZERO),)


def regular(i):
    if i <= 0:
        raise ValueError("A regular parameter must have a positive index.")
    return (_term(i, ZERO),)


def mul(x, a):
    if not x or not a:
        return x
    exponent = o.add(o.log(x), a)
    if len(exponent) == 1 and exponent[0].kind != POWER:
        return exponent
    return (_term(POWER, exponent),)


def relocate(a, k, new):
    if k == new or o.level(a) < k:
        return a
    assert k > 0 and new > 0
    assert all(r < min(k, new) or r >= k for p in a for r in p.levels)
    return tuple(_view(p.template, tuple(r if r < k else r+new-k
                                         for r in p.levels)) for p in a)


def collapse(x, a, k, raw, *, verify=False):
    return o._collapse(x, a, k, raw, verify, _term, relocate)


def from_plain(a):
    """Pack a concrete ordinal DAG without expanding shared subtrees."""
    memo = {}
    pending = [(p, False) for p in a]
    while pending:
        p, ready = pending.pop()
        if p in memo:
            continue
        if ready:
            memo[p] = _term(p.kind, tuple(memo[q] for q in p.body))
        else:
            pending.append((p, True))
            pending.extend((q, False) for q in p.body if q not in memo)
    return tuple(memo[p] for p in a)


@dataclass(frozen=True)
class CompactRank:
    """Canonical packed value. Compare it only to another CompactRank."""

    roots: tuple

    def compare(self, other):
        if not isinstance(other, CompactRank):
            raise TypeError("Expected another CompactRank.")
        return o.cmp(self.roots, other.roots)

    @property
    def width(self):
        return sum(p.template.width for p in self.roots)

    def column(self, index):
        if type(index) is not int or index < 1:
            raise IndexError(index)
        forest = self.roots
        at = parent = 0
        path = []
        while forest:
            for p in forest:
                if at+p.template.width < index:
                    at += p.template.width
                    continue
                at += 1
                j = p.level
                if at == index:
                    return parent, path[j-1] if j else 0
                parent = at
                path[j:] = [at]
                forest = o.children(p)
                break
            else:
                break
        raise IndexError(index)

    def columns(self):
        return o.columns(self.roots)

    def expression(self):
        """Explicit text. Its length may be much larger than the templates."""
        return o.show(self.roots)
