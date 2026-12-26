"""Independent finite checks accompanying the proof. Run with assertions enabled."""
from itertools import combinations, permutations, product
from math import lcm
from digits import tail, common, stable, residue


def lift(k):
    """Lift the common fixed point one base-5 digit at a time, then use CRT."""
    z, q = 0, 1
    for _ in range(k):
        q *= 5
        # Use an exponent congruent to z-1 mod 5^(j-1) and to -1 mod 4.
        z = 3 * pow(2, (z or 4) - 1, q) % q
        z += (-z * pow(q, -1, 4) % 4) * q
        assert z % 4 == 0
    z = ((z * pow(2**k, -1, q)) % q) << k
    assert z % 2**k == 0 and z % 5
    if k >= 2:
        assert z == 3 * pow(2, z - 1, 10**k) % 10**k
    return (2*z - 6) % 10**k


def F(x):
    return ((3 + x % 2) << (1 + x // 2)) - 5


def row(x):
    t = x
    for b in range(x//2, -1, -1):
        t += t - 2*b + 1
    return t


def pure(t, h=3):
    for a in range(t//h, -1, -1):
        t = h*a + F(t - h*a)
    return t


def check_rows():
    for x in range(2048):
        assert F(x) == row(x)
    assert (pure(3), pure(6), pure(7)) == (19, 12283, 50331643)
    for t in range(10):
        q, r = divmod(t, 3)
        z = (3, 4, 6)[r]
        for _ in range(q):
            z = 3 << (z - 1)
        assert pure(t) == 2*z - 5
    for h in (1, 3):
        for y in range(3, 500):
            assert 6 * 2**(y//2) >= y + 7
        for y in range(-h, 65):
            for p in range(33 if y >= 3 else 1):
                w = y + (y + 2*p - 1 if p else 0)
                v = w + h
                for d in range(1, 15):
                    u = y + h*d
                    if d >= 2 and v >= (d+2)*(w+h*d)+2:
                        # The sufficient condition propagates to all larger d.
                        assert (d+3)*(w+h*(d+1))+2 <= 3*((d+2)*(w+h*d)+2)
                        break
                    assert v <= 256
                    Y = F(v)
                    if d != 1 or p:
                        for b in range(u//2+1):
                            if h == 1:
                                added = d*b
                            elif y < 0:
                                added = b*(b+1)//2
                            else:
                                added = sum(max(b-i,0) for i in range(d))
                            assert 2*added <= d*u
                            bound = ((2*u-2*b+2) << (p+added))-1
                            if bound > Y:
                                assert (h,d,u,b,p,bound,Y)==(3,2,4,2,0,47,43)
                                # If taking another record of positive cost, it costs >= 2.
                                assert ((2*5-2+2) << 2)-1 <= Y
                                assert 2*5 + 2*3 - 1 <= Y
                        if h == 1 and d%2 == 0:
                            for k in range(u+1):
                                assert ((2*u-k+2) << (p+d*k//2))-1 <= Y
                    v = Y+h
                else:
                    raise AssertionError("Did not reach induction range")


def masks(n):
    """All labelled simple forests of order n and maximum degree <= 3."""
    pairs = list(combinations(range(n), 2))
    for size in range(n):
        for edges in combinations(pairs, size):
            blocks = [{i} for i in range(n)]
            adj = [set() for _ in range(n)]
            for a, b in edges:
                if blocks[a] is blocks[b]:
                    break
                adj[a].add(b)
                adj[b].add(a)
                union = blocks[a] | blocks[b]
                for i in union:
                    blocks[i] = union
            else:
                if max(map(len, adj)) <= 3:
                    yield adj, blocks


def name(adj, blocks):
    components = {tuple(sorted(part)) for part in blocks}
    return tuple(sorted(('Y' if any(len(adj[i]) == 3 for i in part) else str(len(part)))
                        for part in components))


def contains(a, b):
    """Ordinary subgraph containment for two specified forests, including isolates."""
    if len(a) > len(b):
        return False
    edges = [(i,j) for i in range(len(a)) for j in a[i] if i < j]
    return any(all(f[j] in b[f[i]] for i, j in edges)
               for f in permutations(range(len(b)), len(a)))


def check_small_branches():
    # Every smaller forest can be padded with isolates at these four cuts.
    cases = [(4, (), {'4','Y'}), (5, ('4',), {'1Y','23'}),
             (5, ('Y',), {'5'}), (6, ('Y','5'), {'24','33'})]
    for size, avoid, expect in cases:
        samples = {}
        for adj, blocks in masks(size):
            label = ''.join(name(adj, blocks))
            if 'Y' in avoid and 'Y' in label:
                continue
            if '4' in avoid:
                # A tree with no four-vertex path is a star.
                if any(len(p)>4 for p in blocks) or '4' in label:
                    continue
            if '5' in avoid and any(len(p)>4 for p in blocks):
                continue
            samples[label] = adj
        maximal = {a for a in samples if not any(a != b and contains(samples[a],samples[b])
                                                  for b in samples)}
        assert maximal == expect, (size, avoid, maximal)
    # Verify the packing tests on small pairs by subgraph search.
    graphs = {}
    for n in range(1, 7):
        for adj, blocks in masks(n):
            label = name(adj, blocks)
            if set(label) <= set('123'):
                graphs[(label.count('3'), label.count('2'), n)] = adj
    for (a,b,t), (c,d,s) in product(graphs, repeat=2):
        assert contains(graphs[(a,b,t)],graphs[(c,d,s)]) == (
            a<=c and a+b<=c+d and t<=s)


def check_moduli():
    # All periods for odd parts of moduli <= limit divide this LCM.
    # This finite test uses neither a totient computation nor the CRT.
    limit = 1024
    period = lcm(*range(1, limit+1))
    expect = [None] + [stable(m) for m in range(1, limit+1)]
    for seed in (2, 3, 4, 6, 11):
        z = seed
        for q in range(13):
            for m in range(1, min(2**q, limit)+1):
                assert z % m == expect[m], (seed, q, m)
            if z < limit.bit_length():
                z = 3 << (z-1)
            else:
                z = period + (3 * pow(2, z-1, period)) % period
    for m in range(1, limit+1):
        assert residue('SCG', 0, m) == 6 % m
        assert residue('SSCG', 0, m) == 2 % m
        assert residue('SSCG', 1, m) == 5 % m
        assert residue('SSCG', 3, m) == residue('SCG', 3, m)
        assert residue('SCG', 4, m) == (residue('SCG', 3, m)-1) % m
    # The two seeds differ modulo 5^k at height k, and agree at k+1.
    for k in range(1, 101):
        m = 4 * 5**k
        a, b = 3, 4
        for _ in range(k):
            a, b = (3 * pow(2, z-1, m) % m for z in (a,b))
        assert (a-b) % 5**k and (a-b) % 5**(k-1) == 0
        assert pow(2, a-1, m) == pow(2, b-1, m)


def check_digits():
    table = [(6, 2), (1744155641, 5), (1744155640, 9148290040),
             (1744155639, 1744155639), (1744155638, 1744155638)]
    for n, pair in enumerate(table):
        for kind, expected in zip(('SCG', 'SSCG'), pair):
            assert tail(kind, n, 10) == residue(kind, n, 10**10) == expected
            assert tail(kind, n) % 10**10 == expected
    assert tail('SCG', 1744155643, 10) == 9999999999
    for k in range(1,101):
        assert common(k) == lift(k) == common(100) % 10**k
        assert residue('SCG', 3, 10**k) == tail('SSCG', 3, k)
        q = 5**k
        # Independent check from the unsimplified four-row expression at 11.
        a = F(F(F(2)+3)+3)
        exp = 1+(a+3)//2
        assert exp == 3*2**95
        ring = 4*5**(k-1)
        z5 = 3 * pow(2, exp % ring, q) % q
        ans = ((z5 * pow(2**k,-1,q) % q) * 2**k - 8) % 10**k
        assert ans == tail('SSCG',2,k)
    print("common offset", str(common()).zfill(100))
    for kind, n in [('SSCG',2), ('SSCG',3), ('SCG',1), ('SCG',2), ('SCG',3)]:
        print(f"{kind}({n})", str(tail(kind,n)).zfill(100))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check_rows()
    check_small_branches()
    check_moduli()
    check_digits()
    print("Finite checks passed.")
