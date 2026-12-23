"""Ordinal operations and the standard tree code for marked two-row BMS.

See tower-order.zh-CN.md and tower-standard.zh-CN.md. A sum is a tuple of
principal terms, in non-increasing order. Equal live principal terms share
one object, including when a large standard form repeats an entire subtree.
"""

from functools import lru_cache
from itertools import zip_longest
from weakref import WeakValueDictionary


POWER = -1
ZERO = ()


class _Principal:
    __slots__ = ("kind", "body", "level", "floor", "__weakref__")

    def __init__(self, kind, body):
        self.kind = kind  # POWER for w^body, otherwise i for E_i(body)
        self.body = body
        self.level = kind if kind != POWER else level(body)
        self.floor = eps(body) if kind == POWER else None

    def __repr__(self):
        return show((self,))


_terms = WeakValueDictionary()


def _term(kind, body):
    key = kind, body
    node = _terms.get(key)
    if node is None:
        node = _terms.setdefault(key, _Principal(kind, body))
    return node


def level(a):
    return a[0].level if a else 0


def eps(a):
    """Greatest epsilon number <= a (0 if none)."""
    return a[:1] if a and a[0].kind != POWER else a[0].floor if a else ZERO


ONE = (_term(POWER, ZERO),)


def regular(i):
    if i <= 0:
        raise ValueError("A regular parameter must have a positive index.")
    return (_term(i, ZERO),)


def omega(a):
    if len(a) == 1 and a[0].kind != POWER:
        return a
    return (_term(POWER, a),)


def log(a):
    """Exponent of the leading monomial, a > 0."""
    return a[0].body if a[0].kind == POWER else a[:1]


@lru_cache(maxsize=32768)
def cmp_term(p, q):
    while p is not q:
        if p.level != q.level:
            return 1 if p.level > q.level else -1
        # Compare E_i arguments, ordinary exponents, or use w^E = E.
        a = (p,) if p.kind != POWER and q.kind == POWER else p.body
        b = (q,) if q.kind != POWER and p.kind == POWER else q.body
        for u, v in zip(a, b):
            if u is not v:
                p, q = u, v
                break
        else:
            return (len(a) > len(b)) - (len(a) < len(b))
    return 0


def cmp(a, b):
    for p, q in zip(a, b):
        if p is not q:
            return cmp_term(p, q)
    return (len(a) > len(b)) - (len(a) < len(b))


def maximum(a, b):
    return a if cmp(a, b) >= 0 else b


def add(x, y):
    if not y:
        return x
    i = len(x)
    while i and cmp_term(x[i-1], y[0]) < 0:
        i -= 1
    return x[:i] + y


def mul(x, a):
    """x times omega^a."""
    if not x or not a:
        return x
    return omega(add(log(x), a))


def support(a, k):
    """Largest exposed epsilon atom below Omega_k, or 0."""
    result = ZERO
    pending = list(a)
    seen = set()
    while pending:
        p = pending.pop()
        if p.level < k:
            result = maximum(result, eps((p,)))
        elif p not in seen:
            seen.add(p)
            pending.extend(p.body)
    return result


@lru_cache(maxsize=16384)
def relocate(a, k, new):
    """Shift levels >= k to start at new. Lower parameters stay opaque."""
    if k == new or level(a) < k:
        return a
    memo = {}
    pending = [(p, False) for p in a]
    while pending:
        p, ready = pending.pop()
        if p in memo:
            continue
        if p.level < k:
            memo[p] = p
        elif ready:
            kind = POWER if p.kind == POWER else p.kind + new - k
            memo[p] = _term(kind, tuple(memo[c] for c in p.body))
        else:
            pending.append((p, True))
            pending.extend((c, False) for c in p.body if c not in memo)
    return tuple(memo[p] for p in a)


def collapse(x, a, k, raw, *, verify=False):
    """The principal increment F_k(x,a,raw) of tower-order section 3."""
    return _collapse(x, a, k, raw, verify, _term, relocate)


def _collapse(x, a, k, raw, verify, make, shift):
    """Arithmetic shared by explicit nodes and level-independent templates."""
    assert len(a) == 1 and level(a) == k
    base = maximum(eps(x), eps(raw))
    if verify and cmp(support(a, k), base) > 0:
        raise AssertionError(("parameter bound", x, a, k, raw))
    j = level(base)
    assert j < k
    prefix = base[0].body if base else ZERO
    delta = shift(a, k, j+1)
    if (cmp(x, base) < 0 and raw == base and
            (not prefix or cmp_term(prefix[-1], delta[0]) >= 0)):
        return base
    return (make(j, add(prefix, delta)),)


def show(a):
    """Plain-text syntax. E_i denotes the filtered enumeration in the notes."""
    chunks = []
    pending = [a]
    while pending:
        node = pending.pop()
        if isinstance(node, str):
            chunks.append(node)
        elif isinstance(node, tuple):
            if not node:
                chunks.append("0")
            for j in range(len(node)-1, -1, -1):
                pending.append(node[j])
                if j:
                    pending.append("+")
        elif not node.body:
            chunks.append("1" if node.kind == POWER else "O" + str(node.kind))
        else:
            name = "w" if node.kind == POWER else "E" + str(node.kind)
            chunks.append(name + "(")
            pending.extend((")", node.body))
    return "".join(chunks)


def children(p):
    """Ordered children of a standard monomial."""
    base = eps((p,))
    delta = base[0].body if base else ZERO
    b = log((p,))
    tail = b[1:] if base and b[:1] == base else b
    return delta + tail


def columns(a):
    """Standard parent pairs in preorder. No recursion on the expanded tree."""
    stack = [(p, 0, ()) for p in reversed(a)]
    i = 0
    while stack:
        p, parent, path = stack.pop()
        i += 1
        j = p.level
        yield parent, path[j-1] if j else 0
        path = path[:j] + (i,)
        stack.extend((q, i, path) for q in reversed(children(p)))


def encode(a):
    return tuple(columns(a))


def _sizes(a):
    sizes = {}
    pending = [(p, False) for p in a]
    while pending:
        p, ready = pending.pop()
        if p in sizes:
            continue
        sub = children(p)
        if ready:
            sizes[p] = 1 + sum(sizes[q] for q in sub)
        else:
            pending.append((p, True))
            pending.extend((q, False) for q in sub if q not in sizes)
    return sizes


def width(a):
    sizes = _sizes(a)
    return sum(sizes[p] for p in a)


def column(a, index):
    """One 1-based standard column without materializing preceding columns."""
    if type(index) is not int or index < 1:
        raise IndexError(index)
    sizes = _sizes(a)
    at = parent = 0
    path = []
    forest = a
    while forest:
        for p in forest:
            if at + sizes[p] < index:
                at += sizes[p]
                continue
            at += 1
            j = p.level
            if at == index:
                return parent, path[j-1] if j else 0
            parent = at
            path[j:] = [at]
            forest = children(p)
            break
        else:
            break
    raise IndexError(index)


def read_standard(row):
    """Read a validated standard table, returning None if it is nonstandard."""
    n = len(row)
    heights = [-1]
    children_by_parent = [[] for _ in range(n+1)]
    for i, (p, q) in enumerate(row, 1):
        h = heights[q]+1
        if h > heights[p]+1:
            return None
        heights.append(h)
        children_by_parent[p].append(i)
    terms = [None]*(n+1)
    for i in range(n, -1, -1):
        j = heights[i]
        sub = tuple(terms[t] for t in children_by_parent[i])
        if any(cmp_term(a, b) < 0 for a, b in zip(sub, sub[1:])):
            return None
        if not i:
            break
        cut = 0
        while cut < len(sub) and sub[cut].level > j:
            cut += 1
        delta, tail = sub[:cut], sub[cut:]
        base = (_term(j, delta),) if j or delta else ZERO
        if delta and cmp(support(delta, j+1), base) >= 0:
            return None
        if cmp(eps(tail), base) > 0:
            return None
        terms[i] = mul(base or ONE, tail)[0]
    # This also checks preorder and the nearest lower ancestor convention.
    if any(u != v for u, v in zip_longest(columns(sub), row)):
        return None
    return sub
