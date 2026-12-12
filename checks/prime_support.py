#!/usr/bin/env python3
"""Independent finite checks for OEIS A400042 and A227568,
with the permutation sequences A332765 and A332877.

No dependencies, no network requests. The search over support multiplicities
uses the definition directly. It does not use the two-cut lemma, path witness,
forbidden-pair criterion, or an assumption of monotonicity in r.
"""
from bisect import bisect_right
from collections import Counter
from itertools import combinations, permutations
from math import isqrt


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def support_counts(n, ps):
    return Counter(sum(1 << i for i, p in enumerate(ps) if x % p == 0)
                   for x in range(1, n + 1))


def bad_subset(counts, k, r):
    """Is some (k+1)-set covered at most r times by every r-support?

    A support with outside primes can only gain covered numbers if we
    replace those primes by unused ones at most n, since r <= k = pi(n).
    Each integer in a group has exactly the same covering sets. We can
    therefore branch over counts in [0,multiplicity] without loss.
    """
    masks = [sum(1 << p for p in choice) for choice in combinations(range(k), r)]
    # A Python integer stores a bit for each possible set of r primes.
    marked = [(sum(1 << j for j, s in enumerate(masks) if m & s == m), c)
              for m, c in counts.items()]
    marked.sort(key=lambda t: (-bin(t[0]).count("1"), -t[1]))
    hits, caps = zip(*marked)
    length = len(marked)
    remaining = [0] * (length + 1)
    for i in reversed(range(length)):
        remaining[i] = remaining[i + 1] + caps[i]

    def search(i, need, levels):
        # levels[j] marks the r-sets covering at least j selected numbers.
        if need <= 0:
            return True
        if remaining[i] < need:
            return False
        if levels[r]:
            # A saturated r-set forbids any further integer that it covers.
            capacity = sum(caps[t] for t in range(i, length)
                           if not levels[r] & hits[t])
            if capacity < need:
                return False
        while i < length and levels[r] & hits[i]:
            i += 1
        if i == length:
            return False
        if not hits[i]:
            return search(i + 1, need - caps[i], levels)
        high = min(caps[i], need, r)
        low = max(0, need - remaining[i + 1])
        for amount in range(high, low - 1, -1):
            if amount == 0:
                return search(i + 1, need, levels)
            if hits[i] & levels[r - amount + 1]:
                continue
            new = [lev | (levels[max(0, j - amount)] & hits[i])
                   for j, lev in enumerate(levels)]
            if search(i + 1, need - amount, new):
                return True
        return False

    return search(0, k + 1, [(1 << len(masks)) - 1] + [0] * r)


def from_definition(n):
    ps = primes(n)
    counts = support_counts(n, ps)
    return next(r for r in range(len(ps) + 1)
                if not bad_subset(counts, len(ps), r))


def from_pairs(n):
    if n < 4:
        return 0
    ps = primes(2 * n + 2)
    return min(i + j for i, p in enumerate(ps) for j, q in enumerate(ps)
               if i < j and p * q > n)


def boundary_sizes(m):
    def grow(left, least, parts):
        if left == 0:
            yield sum(x - 1 not in parts or x + 1 not in parts for x in parts)
        else:
            for x in range(least, left + 1):
                yield from grow(left - x, x + 1, parts | {x})
    return set(grow(m, 1, set()))


def sieve(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p) // p + 1)
    return [i for i, on in enumerate(flags) if on]


def onset(ps, t):
    return max(ps[i] * ps[t - 1 - i] for i in range(t // 2))


def fast(n):
    """Evaluate A400042 twice, by level search and by prime counts."""
    if n < 2:
        raise ValueError("The input must be at least 2.")
    if n < 4:
        return 0
    bound = 4 * isqrt(n) + 16
    while True:
        ps = sieve(bound)
        h = bisect_right(ps, isqrt(n))
        if len(ps) >= 2 * h + 1:
            break
        bound *= 2
    low, high = 1, 2 * h + 2
    while high > low + 1:
        mid = (low + high) // 2
        if onset(ps, mid) <= n:
            low = mid
        else:
            high = mid
    # Any clipped prime count is >= 2h+1, already an upper bound
    # for the answer. It cannot decrease this minimum.
    by_count = min(i + max(i + 1, bisect_right(ps, n // ps[i]))
                   for i in range(h + 1))
    assert low == by_count
    return low


def check_permutations():
    ps = primes(40)
    for t in range(2, 10):
        line = circle = ps[t-1] ** 2
        for perm in permutations(ps[:t]):
            cost = max(p * q for p, q in zip(perm, perm[1:]))
            line = min(line, cost)
            circle = min(circle, max(cost, perm[0] * perm[-1]))
        assert line == onset(ps, t), t
        assert (circle == onset(ps, t+1)) == (t == 3 or t >= 5), t
        weave = [ps[i // 2 if i % 2 == 0 else t - 1 - i // 2]
                 for i in range(t)]
        assert circle == max(p * q for p, q in zip(weave, weave[1:] + weave[:1]))
        print(f"t={t}  line={line}  circle={circle}")


def main():
    # OEIS A400042, version 21. The published list stops at 28.
    listed = (0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4,
              5, 5, 5, 5, 5, 5, 5)
    matches = []
    for n in range(2, 40):
        a = from_definition(n)
        assert a == from_pairs(n) == fast(n), n
        if n <= 28:
            assert a == listed[n - 2], n
        if n >= 3:
            m = n - 3
            boundary = boundary_sizes(m)
            b = max(boundary)
            assert b == isqrt(4 * m // 3), m
            assert a <= b, n
            if a == b:
                matches.append(n)
        print(f"n={n:2d}  a(n)={a}  b(n-3)={b if n >= 3 else '-'}", flush=True)
    assert matches == list(range(3, 30)) + list(range(35, 40))
    check_permutations()
    for n in (10**4, 10**6, 10**9, 10**12):
        print(f"a({n:,}) = {fast(n):,}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
