"""SCG and SSCG residues under the empty-graph convention. Python 3.9+.

The structural reduction used here is proved on paper in Proof.zh-CN.md.
For general moduli the Euler chain uses trial division, best for small
moduli or ones with small prime factors. Decimal tails use a separate path.
"""
from argparse import ArgumentParser


def common(digits=100):
    """The common offset (length + n), from modular iteration."""
    if digits < 1:
        raise ValueError("Use a positive precision.")
    precision = max(2, digits)  # 4 divides 10**precision
    m = 10**precision
    z = 3
    while z <= precision:
        z = 3 << (z - 1)
    for _ in range(precision + 1):
        z = 3 * pow(2, z - 1, m) % m
    assert z == 3 * pow(2, z - 1, m) % m
    return (2 * z - 6) % 10**digits


def phi_odd(b):
    """Euler's totient for positive odd b."""
    result, p = b, 3
    while p*p <= b:
        if b % p == 0:
            result -= result // p
            while b % p == 0:
                b //= p
        p += 2
    if b > 1:
        result -= result // b
    return result


def stable(m):
    """Stable residue of f^q(s) modulo m, for s >= 2 and 2**q >= m."""
    if m < 1:
        raise ValueError("Use a positive modulus.")
    chain = []
    while True:
        two = m & -m
        odd = m // two
        if odd == 1:
            break
        m = phi_odd(odd)
        chain.append((two, odd, m))
    z = 0
    for two, odd, period in reversed(chain):
        target = 3 * pow(2, (z - 1) % period, odd) % odd
        z = (target * pow(two, -1, odd) % odd) * two
    return z


def _small(kind, n, modulus):
    if n < 0 or kind not in ("SCG", "SSCG"):
        raise ValueError("Use SCG or SSCG and a natural number.")
    if modulus < 1:
        raise ValueError("Use a positive modulus.")
    if n == 0:
        return (2 if kind == "SSCG" else 6) % modulus
    if kind == "SSCG" and n == 1:
        return 5 % modulus
    if kind == "SSCG" and n == 2:
        return (3 * pow(2, 3 << 95, modulus) - 8) % modulus
    return None


def residue(kind, n, modulus):
    small = _small(kind, n, modulus)
    if small is not None:
        return small
    if (modulus - 1).bit_length() > max(1 << 129, n + 1) // 3:
        raise ValueError("The proved height bound does not cover this modulus.")
    return (2 * stable(modulus) - 6 - n) % modulus


def tail(kind, n, digits=100):
    if digits < 1:
        raise ValueError("Use a positive precision.")
    modulus = 10**digits
    small = _small(kind, n, modulus)
    if small is not None:
        return small
    if digits + 1 > max(1 << 129, n + 1) // 3:
        raise ValueError("The proved height bound does not cover this precision.")
    return (common(digits) - n) % modulus


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=("SSCG", "SCG"))
    cli.add_argument("n", type=int)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("-d", "--digits", type=int, default=100)
    group.add_argument("-m", "--mod", type=int)
    args = cli.parse_args()
    if args.mod is None:
        print(str(tail(args.kind, args.n, args.digits)).zfill(args.digits))
    else:
        print(residue(args.kind, args.n, args.mod))
