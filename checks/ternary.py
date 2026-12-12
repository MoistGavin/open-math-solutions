"""A321839 in O(n) integer operations, with independent checks.

Python 3.9+. Run without arguments to compare the formula against literal
prefix counts and the quartic through n=100. An optional OEIS b321839.txt
file extends the formula and quartic checks to the entire supplied table.
"""
from collections import defaultdict
from pathlib import Path
import sys


def divexact(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(("nonintegral term", a, b))
    return q


def ternary(last):
    """Return counts for lengths 0 through last, inclusive.

    t = x*(1+t+t^2), s = x*(1+s^2). Read coefficients in
    D*A = p*t + q*s + r. D starts with x, so at step n use degree n+1.
    """
    if last < 0:
        raise ValueError("Use last >= 0")
    t, s = [0, 1], [0, 1]
    for n in range(last):
        t.append(divexact((2*n+3)*t[n+1]+3*n*t[n], n+3))
        s.append(divexact(4*n*s[n], n+3))
    a = []
    d = (1, -3, 1, 3, -2)  # D/x
    p = (1, -1, -5, 9, -7, 0, 6, -4)
    q = (0, 1, -1, 0, 0, -1, 1)
    r = (0, -1, -1, 5, -1, -2, 1)
    for n in range(last+1):
        k = n+1
        rhs = sum(v*t[k-j] for j, v in enumerate(p) if j <= k)
        rhs += sum(v*s[k-j] for j, v in enumerate(q) if j <= k)
        rhs += r[k] if k < len(r) else 0
        a.append(rhs-sum(d[j]*a[n-j] for j in range(1, min(n+1, len(d)))))
    return a


def direct(last):
    """Apply exactly the prefix restriction and retain every possible tally."""
    layer = {(0, 0, 0): 1}
    counts = [0]
    for _ in range(last):
        new = defaultdict(int)
        for (a, b, c), weight in layer.items():
            for u, v, w in ((a+1, b, c), (a, b+1, c), (a, b, c+1)):
                if (u == 0 or (u >= v and u >= w)) and (v == 0 or v >= w):
                    new[u, v, w] += weight
        counts.append(sum(v for key, v in new.items() if min(key) > 0))
        layer = new
    return counts


def mul(a, b, limit):
    """Multiply integer polynomials, keeping degrees less than limit."""
    c = [0]*min(limit, len(a)+len(b)-1)
    if a is b:
        for i, u in enumerate(a):
            if 2*i >= len(c):
                break
            c[2*i] += u*u
            for j in range(i+1, min(len(b), len(c)-i)):
                c[i+j] += 2*(u*b[j])
    else:
        for i, u in enumerate(a):
            for j in range(min(len(b), len(c)-i)):
                c[i+j] += u*b[j]
    return c


def check_quartic(a):
    """Evaluate all five polynomial terms of Smirnov's conjecture."""
    n = len(a)

    def product(*factors):
        v = [1]
        for z in factors:
            v = mul(v, z, n)
        return v

    u, v, w = [1, -2], [1, 1], [1, -1]
    shape = [1, 1, -5, 2, -2, 0, 3, -2]
    middle = [1, 1, -14, 4, 47, -59, 56, -101, 66, 36, -113, 137, -75, -34, 64, -24]
    inner = [1, -1, -8, 10, 15, -22, -35, 84, -56, -29, 89, -68, -4, 36, -16]
    constant = [6, -6, -79, 150, 236, -880, 486, 1229, -2065, -137, 3804,
                -4239, -542, 6059, -6085, 456, 4755, -4806, 1103, 1880, -1953,
                512, 344, -288, 64]
    c4 = product([0]*5+[1], u, u, v, v, v, v, *([w]*8))
    c3 = product([0]*3+[-2], u, u, v, v, v, *([w]*6), shape)
    c2 = product([0, 1], u, v, v, w, w, w, w, middle)
    c1 = product([-1], v, u, w, w, shape, inner)
    a2 = mul(a, a, n)
    terms = ([0]*3+constant, mul(a, c1, n), mul(a2, c2, n),
             mul(mul(a2, a, n), c3, n), mul(mul(a2, a2, n), c4, n))
    for i in range(n):
        if sum(f[i] for f in terms if i < len(f)):
            raise ArithmeticError(("quartic failed", i))
    print(f"The quartic vanishes through degree {n-1}.")


def check_table(path):
    expected = [0, 0, 0]
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            n, v = map(int, line.split())
            if n != len(expected):
                raise ValueError(("unexpected table index", path, n))
            expected.append(v)
    if len(expected) == 3:
        raise ValueError(("empty table", path))
    a = ternary(len(expected)-1)
    if a != expected:
        raise ArithmeticError("Mismatch with OEIS table")
    print(f"All {len(a)-3} table entries match, including a({len(a)-1}).")
    check_quartic(a)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 ternary.py [b321839.txt]")
    a = ternary(100)
    if a != direct(100):
        raise ArithmeticError("Mismatch with direct enumeration")
    print("The formula agrees with direct prefix counts through n = 100.")
    check_quartic(a)
    if len(sys.argv) == 2:
        check_table(sys.argv[1])
