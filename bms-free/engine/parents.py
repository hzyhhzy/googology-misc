"""Absolute parent addresses, arbitrary finite height. No ordinal evaluator needed."""
from __future__ import annotations
from collections.abc import Iterator
from typing import NamedTuple

Column = tuple[int, ...]
Row = tuple[Column, ...]


def parse(s: str) -> Row:
    """Read (0,0)(1)(2,1) or 0 10 21, padding omitted trailing zeroes."""
    import re
    s = s.translate(str.maketrans("（），", "(),"))
    s = re.sub(r"\s*,\s*", ",", s)
    s = re.sub(r"\(\s+", "(", s)
    s = re.sub(r"\s+\)", ")", s)
    s = re.sub(r"\)\s*,?\s*\(", ") (", s)
    def column(part):
        if part.startswith("(") and part.endswith(")"):
            return tuple(int(x or "0") for x in part[1:-1].split(","))
        return tuple(map(int, part.split(",") if "," in part else part))
    p=tuple(column(part) for part in s.split())
    h=max(map(len,p),default=1)
    return tuple(c+(0,)*(h-len(c)) for c in p)


def matrix_text(row: Row) -> str:
    """Unabridged numerical or parent-address table, without inter-column spaces."""
    return "".join("("+",".join(map(str,c))+")" for c in row)


def fmt(row: Row) -> str:
    return " ".join(f"({c[0]})" if len(c)==1 and c[0]>=10 else
                    ("," if max(c) >= 10 else "").join(map(str, c)) for c in row)


def relative(block: Row, old: int, new: int) -> Row:
    """Translate a contiguous block with all external references earlier than old."""
    return tuple(tuple(y-old+new if y>=old else y for y in c) for c in block)


def diagonal(height: int, width: int) -> Row:
    if height < 1 or width < 0:
        raise ValueError("positive height and nonnegative width required")
    return tuple((i,) * height for i in range(width))


def chain(row: Row, i: int, r: int) -> Iterator[int]:
    """Parents of i at zero-based row r, starting with its immediate parent."""
    while i:
        i = row[i - 1][r]
        if i:
            yield i


def validate(row: Row) -> int:
    if not row:
        return 0
    height = len(row[0])
    if not height:
        raise ValueError("height is zero")
    for i, c in enumerate(row, 1):
        if len(c) != height:
            raise ValueError(f"column {i} has a different height")
        for r, x in enumerate(c):
            if type(x) is not int or not 0 <= x < i:
                raise ValueError(f"out of range at column {i}, row {r+1}")
            if r and x and x not in chain(row, i, r - 1):
                raise ValueError(f"off the previous chain at column {i}, row {r+1}")
    return height


def tables(height: int, width: int, prefix: Row = ()) -> Iterator[Row]:
    """Enumerate valid continuations of a valid prefix up to exact width."""
    if height < 1 or len(prefix) > width:
        return
    if len(prefix) == width:
        yield prefix
        return

    def grow(c: Column):
        r = len(c)
        yield from tables(height, width, prefix + (c + (0,)*(height-r),))
        if r == height:
            return
        prev = len(prefix) if not c else c[-1]
        while prev:
            yield from grow(c + (prev,))
            prev = prev-1 if not r else prefix[prev-1][r-1]
    yield from grow(())


def control(col: Column) -> int:
    """The number of the last positive row, or 0."""
    return next((r for r in range(len(col), 0, -1) if col[r-1]), 0)


def depths(row: Row) -> Row:
    if not row:
        return ()
    history = [(-1,)*len(row[0])]
    for c in row:
        history.append(tuple(history[x][r]+1 for r,x in enumerate(c)))
    return tuple(history[1:])


def natural(matrix: Row) -> Row:
    """Recover the numerical BM4 nearest-lower parent pointers."""
    links = []
    for i, c in enumerate(matrix):
        v = i
        ptr = []
        for r, x in enumerate(c):
            while v and matrix[v-1][r] >= x:
                v = links[v-1][r-1] if r else v-1
            ptr.append(v)
        links.append(tuple(ptr))
    return tuple(links)


def expand(row: Row, k: int, *, limit=None) -> Row:
    """One actual expansion. With limit, retain only the first limit columns."""
    if not row or k < 0:
        raise ValueError("need a nonempty table and k >= 0")
    last = row[-1]
    m = control(last)
    result = list(row[:-1][:limit])
    if not m or not k:
        return tuple(result)
    u = last[m-1]
    gap = len(row) - u
    for b in range(1,k+1):
        if limit is not None and len(result) >= limit:
            break
        result.append(tuple(x+(b-1)*gap for x in last[:m-1]) + row[u-1][m-1:])
        for c in row[u:-1]:
            if limit is not None and len(result) >= limit:
                break
            result.append(tuple(x+b*gap if x >= u else x for x in c))
    return tuple(result)


def lower(row: Row) -> Row:
    return expand(row,1,limit=len(row))


def standard_path(row: Row, start: Row | None = None):
    """Return a compressed real descent certificate, or None.

    The move (k,t) means expansion k and then t last-column deletions.
    An optional start must itself be standard of the same height.
    """
    height = validate(row)
    if not row:
        return [] if not start else [(0, len(start)-1)]
    state = diagonal(height,len(row)) if start is None else start
    h = len(row)
    moves = []
    i = 0
    while True:
        while i < h and i < len(state) and row[i] == state[i]:
            i += 1
        if i == h:
            if h < len(state):
                moves.append((0,len(state)-h-1))
            return moves
        if i == len(state) or state[i] < row[i]:
            return None
        if len(state) > i+1:
            moves.append((0,len(state)-i-2))
            state = state[:i+1]
        u = state[-1][control(state[-1])-1]
        if not u:
            return None
        gap = i+1-u
        k = (h-i+gap-1)//gap
        moves.append((k,i+k*gap-h))
        state = expand(state,k,limit=h)


class Hit(NamedTuple):
    """Trim to width, descend by T 'skip' times, then move k and drop 'drops'."""
    width: int
    skip: int
    final: Column
    k: int
    drops: int


def costs(row: Row):
    """Joint dynamic program for lengths of same-width descent runs."""
    if not row:
        return []
    h = len(row[0])
    counts = [(0,)*h]
    for c in row:
        w = [0]*h
        d = 1
        for j in range(h-1,-1,-1):
            d += counts[c[j]][j]
            w[j] = d
        counts.append(tuple(w))
    return counts


def seek(prefix: Row, cur: Column, target: Column, counts=None):
    """Find a target column on the T descent with fixed prefix.

    Return (number of T steps, predecessor) or None. Time polynomial also
    when height is a variable. With no counts the first field is not used.
    """
    h = len(cur)
    d = 0
    last = None
    for r in range(h):
        while cur[r] > target[r]:
            if counts:
                d += sum(counts[cur[j]][j] for j in range(r+1,h)) + 1
            last = cur[:r+1] + (0,)*(h-r-1)
            cur = cur[:r]+prefix[cur[r]-1][r:]
        if cur[r] < target[r]:
            return None
    return d,last


def compressed_path(row: Row, start: Row | None = None, *, count=True):
    """Return real descent instructions with T-runs coded by a binary integer.

    The last trim to len(row) is implicit. 'count=False' is for decision only.
    """
    h = validate(row)
    if not row:
        return []
    state = diagonal(h,len(row)) if start is None else start
    if start is not None and start and len(start[0])!=h:
        raise ValueError("inconsistent heights")
    counts = costs(row) if count else None
    path = []
    n = len(row)
    for i,wanted in enumerate(row):
        if i>=len(state) or state[i]<wanted:
            return None
        if state[i]==wanted:
            continue
        block = seek(row[:i],state[i],wanted,counts)
        if block is None:
            return None
        d,last = block
        u = last[control(last)-1]
        gap = i+1-u
        k = (n-i+gap-1)//gap
        if count:
            path.append(Hit(i+1,d-1,last,k,i+k*gap-n))
        state = expand(row[:i]+(last,),k,limit=n)
    return path


def replay_compressed(start: Row, target: Row, path, *, literal=False):
    """Replay a certificate. literal=True performs each actual T-operation."""
    counts = costs(target)
    s = start
    for width,skip,last,k,drops in path:
        assert 0 < width <= min(len(s),len(target))
        s = s[:width]
        assert s[:-1]==target[:width-1]
        if literal:
            for _ in range(skip):
                s = lower(s)
            assert s[-1]==last
        else:
            assert seek(s[:-1],s[-1],last,counts) is not None
            assert seek(s[:-1],s[-1],last,counts)[0]==skip
            s = s[:-1]+(last,)
        s = replay(s,[(k,drops)])
    assert s[:len(target)]==target
    return s[:len(target)]


def standard(row: Row) -> bool:
    return compressed_path(row,count=False) is not None


def replay(row: Row, path) -> Row:
    for k, drops in path:
        row = expand(row,k)
        if not 0 <= drops <= len(row):
            raise ValueError("bad deletion count")
        if drops:
            row = row[:-drops]
    return row


def covers(small: Row, large: Row, positions) -> bool:
    """Check the 1-based image of a proposed same-row ancestor embedding."""
    pos = (0,)+tuple(positions)
    return (len(pos)==len(small)+1 and pos[-1] <= len(large)
            and all(i<j for i,j in zip(pos,pos[1:]))
            and all(not x or pos[x] in chain(large,pos[i],r)
                    for i,c in enumerate(small,1) for r,x in enumerate(c)))

def successors(prefix: Row, height: int) -> Iterator[Row]:
    """All one-column standard extensions of a standard prefix, decreasing."""
    n = len(prefix)+1
    state=diagonal(height,n)
    for i,c in enumerate(prefix):
        if state[i]==c:
            continue
        found=seek(prefix[:i],state[i],c)
        if found is None:
            return
        _,last=found
        gap=i+1-last[control(last)-1]
        state=expand(prefix[:i]+(last,),(n-i+gap-1)//gap,limit=n)
    while True:
        yield state
        if not state[-1][0]:
            return
        state=lower(state)


def standards(height: int, width: int, prefix: Row=()) -> Iterator[Row]:
    """Exact width, descending order. Supply a standard prefix if desired."""
    if len(prefix)==width:
        yield prefix
    elif len(prefix)<width:
        for a in successors(prefix,height):
            yield from standards(height,width,a)
