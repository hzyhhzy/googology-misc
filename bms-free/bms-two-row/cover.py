"""Finite certificates by matching parent edges in one fundamental sequence."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Instruction:
    slot: int
    low: int
    high: int
    next: int


def instruction_stream(row: tuple, infinite: bool) -> list[Instruction]:
    """A register stores the last instance of one original column (0 is empty)."""
    if not infinite:
        return [Instruction(i, p, q, i) for i, (p, q) in enumerate(row, 1)]
    p, q = row[-1]
    root = q or p
    if not root:
        raise ValueError("An infinite stream requires a limit.")
    initial = row[:-1]
    result = [Instruction(i, a, b, i) for i, (a, b) in enumerate(initial, 1)]
    for slot in range(root, len(row)):
        a, b = initial[slot - 1]
        if slot == root and q:
            a = p
        result.append(Instruction(slot, a, b, len(result) + 1))
    last = result[-1]
    result[-1] = Instruction(last.slot, last.low, last.high, len(initial))
    return result


def embeddings(source: tuple, target: tuple, infinite: bool = False,
               state_limit: int | None = None) -> bool | None:
    """In infinite mode, match arbitrarily many source copies into target copies.

    True/False are decisions; None only reports an explicit exploration budget.
    Every target register holds the live source images in its two ancestor chains.
    """
    src = instruction_stream(source, infinite)
    dst = instruction_stream(target, infinite)
    if not src:
        return True
    if not dst or (not infinite and len(source) > len(target)):
        return False
    # The first half of a mask represents row 1, the second half row 2.
    width = len(source)
    low_bits = (1 << width) - 1
    source_masks = []
    for insn in src:
        low = 1 << (insn.low - 1) if insn.low else 0
        high = 1 << (width + insn.high - 1) if insn.high else 0
        mark = (1 << (insn.slot - 1)) | (1 << (width + insn.slot - 1))
        source_masks.append((low | high, mark))
    initial = (0, 0, (0,) * (len(target) + 1))
    ids = {initial: 0}
    pending = deque([initial])
    edges = []
    while pending:
        i, j, registers = pending.popleft()
        if i == len(src):
            return True
        outgoing = []
        if j != len(dst):
            target_step = dst[j]
            ancestors = ((registers[target_step.low] & low_bits) |
                         (registers[target_step.high] & ~low_bits))
            s = target_step.slot
            skipped = registers[:s] + (ancestors,) + registers[s + 1:]
            moves = [(i, target_step.next, skipped, False)]
            needed, mark = source_masks[i]
            if ancestors & needed == needed:
                # Check first: at a high seam the source may need its old slot.
                matched = list(v & ~mark for v in skipped)
                matched[s] |= mark
                moves.append((src[i].next, target_step.next, tuple(matched), True))
            for si, sj, values, matched in moves:
                state = (si, sj, values)
                index = ids.get(state)
                if index is None:
                    if state_limit is not None and len(ids) >= state_limit:
                        return None
                    index = len(ids)
                    ids[state] = index
                    pending.append(state)
                outgoing.append((index, matched))
        edges.append(outgoing)
    if not infinite:
        return False
    return _has_productive_cycle(edges)


def lowering_embeddings(source: tuple, target: tuple, infinite: bool = False,
                        state_limit: int | None = None) -> bool | None:
    """Simulate a column after lowering it when it becomes terminal.

    A register holds (exact source image, inclusive second ancestors,
    reachable pairs). Pair (p,q) is bit p*(N+1)+q. The extra global mask
    checks inheritance when a source column is used as a high target.
    """
    src = instruction_stream(source, infinite)
    dst = instruction_stream(target, infinite)
    if not src:
        return True
    if not dst or (not infinite and len(source) > len(target)):
        return False
    stride = len(source)+1
    erase = [0]
    for s in range(1, stride):
        erase.append(~sum(1 << (i*stride+j) for i in range(stride)
                          for j in range(stride) if i == s or j == s))
    initial = 0, 0, 1, ((0, 0, 1),)*(len(target)+1)
    ids = {initial: 0}
    pending = deque([initial])
    edges = []
    while pending:
        i, j, ok, regs = pending.popleft()
        if i == len(src):
            return True
        outgoing = []
        if j < len(dst):
            a, b = src[i], dst[j]
            image, _, pairs = regs[b.low]
            ancestors = regs[b.high][1]
            if image:
                pairs |= (ancestors | 1) << (stride*image)
            slot = b.slot
            skipped = regs[:slot] + ((0, ancestors, pairs),) + regs[slot+1:]
            moves = [((i, b.next, ok, skipped), False)]
            if ok & (1 << a.high) and pairs & (1 << (stride*a.low+a.high)):
                s = a.slot
                bit = 1 << s
                good = ((ok | bit) if (ancestors | 1) & (1 << a.high)
                        else (ok & ~bit))
                # Match against the previous copy before retiring a source slot.
                marked = [(0 if m == s else m, mask & ~bit, r & erase[s])
                          for m, mask, r in skipped]
                marked[slot] = (s, (ancestors & ~bit) | bit, pairs & erase[s])
                moves.append(((a.next, b.next, good, tuple(marked)), True))
            for state, matched in moves:
                new = ids.get(state)
                if new is None:
                    if state_limit is not None and len(ids) >= state_limit:
                        return None
                    new = len(ids)
                    ids[state] = new
                    pending.append(state)
                outgoing.append((new, matched))
        edges.append(outgoing)
    return _has_productive_cycle(edges) if infinite else False


def _has_productive_cycle(edges: list) -> bool:
    """Kosaraju SCCs, with no recursion limit for long alignment prefixes."""
    seen = bytearray(len(edges))
    reverse = [[] for _ in edges]
    for u, outgoing in enumerate(edges):
        for v, _ in outgoing:
            reverse[v].append(u)
    postorder = []
    for root in range(len(edges)):
        if seen[root]:
            continue
        stack = [(root, False)]
        while stack:
            u, done = stack.pop()
            if done:
                postorder.append(u)
            elif not seen[u]:
                seen[u] = 1
                stack.append((u, True))
                stack.extend((v, False) for v, _ in edges[u] if not seen[v])
    component = [-1] * len(edges)
    for root in reversed(postorder):
        if component[root] >= 0:
            continue
        component[root] = root
        queue = [root]
        while queue:
            u = queue.pop()
            for v in reverse[u]:
                if component[v] < 0:
                    component[v] = root
                    queue.append(v)
    return any(matched and component[u] == component[v]
               for u, outgoing in enumerate(edges) for v, matched in outgoing)


def second_phases(target):
    """Register phases of target[k][1], omitting its bounded final partial block."""
    low, high = target[-1]
    root = high or low
    original = [(i, p, q) for i, (p, q) in enumerate(target[:-1], 1)]
    loop = original[root - 1:].copy()
    if high:
        slot, _, q = loop[0]
        loop[0] = (slot, low, q)
    _, last_p, last_q = loop[-1]
    second_root = last_q or last_p
    if not 0 < second_root < root:
        return None
    width = len(original)

    def shifted(slot):
        return slot + width if slot >= second_root else slot

    def move(insn):
        i, a, b = insn
        return shifted(i), shifted(a), shifted(b)

    copied = [move(insn) for insn in original[second_root - 1:]]
    if last_q:
        i, _, b = copied[0]
        copied[0] = (i, last_p, b)
    bridge = loop[:-1] + copied
    return original, loop, bridge, list(map(move, loop))


def two_step_cover(source, target, state_limit=6000):
    """Cover source[k] in target[j][1], allowing j to grow with k."""
    if not source or not target or not source[-1][0] or not target[-1][0]:
        return False
    phases = second_phases(target)
    if phases is None:
        return embeddings(source, target, True, state_limit)
    start, first, bridge, second = phases
    src = instruction_stream(source, True)
    w = len(source)
    low_mask = (1 << w) - 1
    masks = []
    for insn in src:
        lo = 1 << (insn.low - 1) if insn.low else 0
        hi = 1 << (w + insn.high - 1) if insn.high else 0
        bit = 1 << (insn.slot - 1)
        masks.append((lo | hi, bit | (bit << w)))

    def traverse(state, block):
        active = {state: False}
        for slot, a, b in block:
            after = {}
            for (i, regs), advanced in active.items():
                anc = (regs[a] & low_mask) | (regs[b] & ~low_mask)
                kept = regs[:slot] + (anc,) + regs[slot + 1:]
                skip = (i, kept)
                after[skip] = advanced or after.get(skip, False)
                needed, mark = masks[i]
                if anc & needed == needed:
                    used = [v & ~mark for v in kept]
                    used[slot] |= mark
                    after[src[i].next, tuple(used)] = True
            if len(after) > state_limit:
                raise OverflowError
            active = after
        return active

    def macro_graph(initial, block):
        states = list(initial)
        indices = {state: i for i, state in enumerate(states)}
        edges = []
        for state in states:
            outgoing = []
            for dest, matched in traverse(state, block).items():
                i = indices.get(dest)
                if i is None:
                    if len(states) >= state_limit:
                        raise OverflowError
                    i = len(states)
                    indices[dest] = i
                    states.append(dest)
                outgoing.append((i, matched))
            edges.append(outgoing)
        return states, edges

    try:
        regs = (0,) * (2 * (len(target) - 1) + 1)
        states, graph = macro_graph(traverse((0, regs), start), first)
        if _has_productive_cycle(graph):
            return True
        # Eliminate DAG sources. Survivors lie on or downstream of a cycle,
        # hence occur after arbitrarily many copies of the first period.
        degree = [0] * len(states)
        for edges in graph:
            for dest, _ in edges:
                degree[dest] += 1
        todo = [i for i, d in enumerate(degree) if d == 0]
        while todo:
            i = todo.pop()
            for dest, _ in graph[i]:
                degree[dest] -= 1
                if not degree[dest]:
                    todo.append(dest)
        middle = set()
        for state, incoming in zip(states, degree):
            if incoming:
                middle.update(traverse(state, bridge))
                if len(middle) > state_limit:
                    raise OverflowError
        _, graph = macro_graph(middle, second)
        return _has_productive_cycle(graph)
    except OverflowError:
        return None
