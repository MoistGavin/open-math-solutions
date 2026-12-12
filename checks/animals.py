"""Half-plane directed animals on L_(d+1), for any positive odd d.

Python 3.9+. With no arguments, compare independent layer counts to the
positive recurrence and check the defining algebraic equations. Optionally
pass OEIS tables b259757.txt and b295537.txt in that order for longer tests.
"""
from functools import lru_cache
from math import comb
from pathlib import Path
import sys


def animals(d, last):
    """Return a[0:last+1], counting animals with 1 through last+1 sites.

    Compute the triangular recurrence from HalfAnimals.count_successor.
    P = 1 + x*A. Keep coefficients of P^j in powers[j], up to j=d.
    The work is O(d*last**2) integer operations for last >= 1.
    """
    if last < 0 or d < 1 or d % 2 == 0:
        raise ValueError("Use last >= 0 and a positive odd d")
    values = [1]
    powers = [[] for _ in range(d+1)]
    sums = []
    for n in range(last):
        powers[1].append(1 if n == 0 else values[n-1])
        for j in range(2, d+1):
            powers[j].append(sum(powers[j-1][i]*powers[1][n-i] for i in range(n+1)))
        sums.append(sum(powers[j][n] for j in range(1, d+1, 2)))
        values.append(sum(values[i]*sums[n-i] for i in range(n+1)))
    return values


def direct(d, last):
    """Count by rows of actual sites (i,h), using no generating functions.

    Bit i represents column i. From i one may choose any children i..i+d
    in the next row, subject to the wall. Aggregate choices that lead to
    the same set of candidates in the following row.
    """
    if last < 0 or d < 1:
        raise ValueError("Use last >= 0 and d >= 1")
    block = (1 << (d+1)) - 1

    @lru_cache(maxsize=None)
    def extend(h, n, candidates):
        # n more sites, with the first available row at height h.
        if n == 0:
            return 1
        result = comb(bin(candidates).count("1"), n)  # All n in row h.
        if n == 1:
            return result
        bound = (1 << (d*(h+1)//2 + 1)) - 1
        choices = {(0, 0): 1}
        while candidates:
            site = candidates & -candidates
            candidates ^= site
            children = (site*block) & bound
            # The old entries exclude this site. Add choices including it.
            for (k, mask), ways in tuple(choices.items()):
                if k+1 < n:
                    new = k+1, mask | children
                    choices[new] = choices.get(new, 0) + ways
        return result + sum(ways*extend(h+1, n-k, mask)
                            for (k, mask), ways in choices.items() if k)

    first = (1 << (d//2 + 1)) - 1
    result = [extend(1, n, first) for n in range(last+1)]
    extend.cache_clear()
    return result


def check_equation(d, p):
    """Multiply truncated polynomials directly and check P^2=1+x+x*P^(d+2)."""
    def mul(a, b):
        return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(p))]

    left = mul(p, p)
    power = left
    for _ in range(d):
        power = mul(power, p)
    right = [1] + power[:-1]
    if len(p) > 1:
        right[1] += 1
    if left != right:
        raise ArithmeticError(("equation failed", d))


def test_direct():
    for d, last in ((1, 20), (3, 18), (5, 15), (7, 11), (9, 10)):
        counts = animals(d, last)
        expected = direct(d, last)
        if counts != expected:
            raise ArithmeticError(("direct count failed", d, counts, expected))
        check_equation(d, [1]+counts)
        print(f"L_{d+1} matches direct counts through n = {last}, a({last}) = {counts[-1]}.")


def check_table(d, name, path):
    expected = []
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            n, v = map(int, line.split())
            if n != len(expected):
                raise ValueError(("unexpected table index", path, n))
            expected.append(v)
    if len(expected) < 2:
        raise ValueError(("no animal counts", path))
    p = [1] + animals(d, len(expected)-2)
    if p != expected:
        raise ArithmeticError(("table discrepancy", name))
    check_equation(d, p)
    print(f"{name} matches all {len(p)} supplied terms, including the initial 1.")


if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        raise SystemExit("Usage: python3 animals.py [b259757.txt b295537.txt]")
    test_direct()
    if len(sys.argv) == 3:
        check_table(3, "A259757", sys.argv[1])
        check_table(5, "A295537", sys.argv[2])
