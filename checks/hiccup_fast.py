"""Exact random access to OEIS A403092, no stored table needed.

Run with one or more positive integer indices. O(log n) integer operations
on O(log n)-bit operands, with constant extra storage in integer registers.
Python 3.9+. The direct recurrence at the start handles indices below 71.
"""
import sys


def anchor(s, q, d):
    """Index of the initial omission of this generation."""
    r = 2*q + 2 - d
    v = (2*d**3 + 3*d*d + 32*q*q + 192*q
         - 3*(d % 2) - 12*r*(r+1) - 194*d - 288*s - 536)
    if v % 24:
        raise ArithmeticError("Nonintegral generation anchor")
    return v // 24


def generation(n):
    """Return q, d, z, r for the generation containing term n >= 71."""
    if n < 71:
        raise ValueError("Generation indexing starts at term 71.")
    s, q = 0, 7
    while anchor(s+1, 2*q, 2*q+1)+2 <= n:
        s, q = s+1, 2*q
    lo, hi = max(9, q+1), 2*q+3
    while lo+1 < hi:
        m = (lo+hi)//2
        if anchor(s, q, m)+2 <= n:
            lo = m
        else:
            hi = m

    d, r = lo, 2*q+2-lo
    z = anchor(s, q, d)
    return q, d, z, r


def lookup(n):
    """Return a(n), using one-based indexing."""
    if n < 1:
        raise ValueError("A403092 starts at index 1.")
    if n < 71:
        x = 3
        seen = {x}
        for i in range(2, n+1):
            x += 1 if (i in seen if i-5 in seen else i-2 in seen) else 2
            seen.add(x)
        return x

    _, d, z, r = generation(n)
    w = z+(d+1)**2//4+r-8
    k = n-(z+2)
    # a(z+2) is w+1. Read the kth subsequent term in the next generation.
    r, d = (r-1, d+1) if r else (d-1, d-1)
    if k < r+4:
        return w+1+k
    x = w+r+5
    k -= r+4

    lo, hi = 0, (d-8)//2+1
    while lo+1 < hi:
        m = (lo+hi)//2
        if m*(d-m) <= k:
            lo = m
        else:
            hi = m
    m = lo
    j = d-2*m
    u = k-m*(d-m)
    # At the end of the descent, the remaining spacings are 4,3 or 5,4,3.
    correction = 0
    if j == 8:
        correction = int(u >= 3)
    elif j == 9:
        correction = int(u >= 4) + int(u >= 7)
    return x+1+k+m+correction


def longest(n):
    """Length of the longest run of ones among the first n gaps."""
    if n < 0:
        raise ValueError("The number of gaps must be nonnegative.")
    if n < 70:
        x = 3
        seen = {x}
        best = current = 0
        for i in range(2, n+2):
            unit = i in seen if i-5 in seen else i-2 in seen
            current = current+1 if unit else 0
            best = max(best, current)
            x += 1 if unit else 2
            seen.add(x)
        return best

    # The first n gaps end at term n+1. At term z+2 we've already
    # completed the current generation and stepped over its last omission.
    q, d, z, r = generation(n+1)
    best = max(10 if q == 7 else q+4, d-2)
    k = n+1-(z+2)
    r, d = (r-1, d+1) if r else (d-1, d-1)
    # Only the first two spacings of this generation can improve the record.
    return max(best, min(k, r+3), min(max(0, k-(r+4)), d-2))


if __name__ == "__main__":
    for arg in sys.argv[1:] or ("1", "71", "10000000", "1000000000000000000", str(10**60)):
        i = int(arg)
        print(i, lookup(i), longest(i))
