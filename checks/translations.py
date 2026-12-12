"""Finite transitivity requirements in Z^r. Pure Python 3.9+.

The decision below uses common prime factors and finite character tests.
The checker separately enumerates the restrictions of the classified spectra
by removing lines and kernels. The two procedures must agree for every
choice of required vectors in each test window.
"""
from itertools import product
from math import gcd
from functools import lru_cache


def content(v):
    return gcd(*v)


def parallel(v, w):
    return all(x*b == y*a for x, y in zip(v, w) for a, b in zip(v, w))


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


@lru_cache(None)
def separating(required, p, rank):
    """Find a character that misses every point of required."""
    return next((c for c in product(range(p), repeat=rank)
                 if all(dot(c, w) % p for w in required)), None)


def implies(required, v):
    """Return True exactly when transitivity of required forces that of v."""
    given = tuple(required)
    if not v or any(len(w) != len(v) for w in given):
        raise ValueError("Use a common positive rank")
    if any(not any(w) for w in given):
        return True
    if not any(v) or not any(parallel(v, w) for w in given):
        return False
    return all(separating(given, p, len(v)) is None for p in factors(content(v)))


def compatible(required, forbidden):
    """All negative requirements are imposed simultaneously."""
    given = tuple(required)
    return not any(implies(given, v) for v in forbidden)


# Independent check from the parametrization by excluded lines and kernels.
def direction(v):
    scale = content(v)
    if next(x for x in v if x) < 0:
        scale = -scale
    return tuple(x//scale for x in v)


def models(window):
    """Enumerate every possible restriction to this window.

    Active primes larger than the largest coordinate magnitude can only
    remove complete lines here. At such a prime, all visible nonzero
    multiples of the same primitive generator have invertible multipliers.
    Choices about those lines are already represented by the line masks.
    """
    d = len(window[0])
    by_line = {}
    for i, v in enumerate(window):
        if any(v):
            a = direction(v)
            by_line[a] = by_line.get(a, 0) | (1 << i)
    options = {0}
    for mask in by_line.values():
        options |= {m | mask for m in options}
    maximum = max(abs(x) for v in window for x in v)
    for p in range(2, maximum+1):
        if any(p % q == 0 for q in range(2, p)):
            continue
        new = set(options)  # no restriction at this prime
        for c in product(range(p), repeat=d):
            if not any(c):
                continue
            kept = sum(1 << i for i,v in enumerate(window) if dot(v,c) % p)
            new.update(m & kept for m in options)
        options = new
    options.add((1 << len(window))-1)  # the singleton shift
    return options


def compare(window):
    options = models(window)
    n = len(window)
    for mask in range(1 << n):
        required = [v for i,v in enumerate(window) if (mask >> i) & 1]
        predicted = sum(1 << i for i,v in enumerate(window) if implies(required, v))
        intersection = (1 << n)-1
        for m in options:
            if m & mask == mask:
                intersection &= m
        if predicted != intersection or predicted not in options:
            raise ArithmeticError((window, required, predicted, intersection))
    print(f"Rank {len(window[0])}, {len(options):,} spectra, "
          f"{1<<n:,} choices of required vectors checked.")
    return 1 << n


def check():
    axes = [(1,0), (0,1)]
    triple = axes + [(1,1)]
    four = triple + [(1,-1)]
    cases = [
        (axes, [(2,0)], True),
        (triple, [(2,0)], False),
        (triple, [(0,4)], False),
        (triple, [(-8,-8)], False),
        (triple, [(3,0), (0,6), (3,3)], True),
        (triple, [(1,-1)], True),
        (four, [(6,0)], False),
        (four, [(5,0)], True),
        ([(0,0)], [(4,3)], False),
        ([], [(0,0), (4,3)], True),
        ([(1,0,0),(0,1,0),(1,1,0)], [(2,0,0)], False),
        ([(1,0,0),(0,1,0),(1,1,0)], [(0,0,1)], True),
    ]
    for yes,no,expected in cases:
        if compatible(yes,no) != expected:
            raise ArithmeticError((yes,no))
    print(f"Matched all {len(cases)} examples in TranslationExamples.lean.")
    windows = [
        [(i,) for i in (-6,-3,-2,-1,0,1,2,3,4,5,6,7,8)],
        [(0,0), (1,0), (0,1), (1,1), (1,-1), (1,2), (-2,-1),
         (2,0), (-3,0), (4,4), (0,6), (3,6), (0,-2), (3,-3)],
        [(0,0,0), (1,0,0), (0,1,0), (1,1,0), (1,-1,0), (0,0,1),
         (0,1,1), (1,1,1), (2,0,0), (1,0,1), (3,-3,0), (0,0,-3)],
    ]
    total = sum(compare(window) for window in windows)
    print(f"Every predicted minimum is realized in all {total:,} tests.")


if __name__ == "__main__":
    check()
