"""Check the Eisenstein visibility formula for OEIS A401675.

Run with Python 3.8+ and no dependencies. The default test uses the SHA-256
of the 10,001 decimal values, joined by commas without a final newline,
from Karan Sharma's https://oeis.org/A401675/b401675.txt (12 December 2026).
An optional argument gives a local copy for direct row-by-row checks.
"""

from hashlib import sha256
from math import gcd, isqrt, log, pi
from pathlib import Path
import sys


DIGEST = "28d891395370cd1538ba21ca6742b9ff5604f0054835a33be60e0eefd968c6e7"
DEPTH = 10000

# Consecutive unit steps in the basis 1,ω. The source program expresses
# the same spiral in the basis 1,1+ω.
DIRECTIONS = [(1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1), (1, 0)]


def ring(n):
    return (isqrt(12*n - 3) + 3)//6 if n else 0


def endpoint(n):
    if not n:
        return 0, 0
    r = ring(n)
    distance = n - 3*r*(r-1)
    x, y = 0, -r
    for dx, dy in DIRECTIONS:
        length = min(r, distance)
        x += length * dx
        y += length * dy
        distance -= length
    return x, y


def mobius(top):
    mu = [0] + [1] * top
    primes = [True] * (top + 1)
    for p in range(2, top+1):
        if not primes[p]:
            continue
        for k in range(p, top+1, p):
            primes[k] = False
            mu[k] *= -1
        for k in range(p*p, top+1, p*p):
            mu[k] = 0
    return mu


def residue_count(r, earlier, x, y, d):
    """Count earlier points in the endpoint's residue class modulo d."""
    forms = (x-y, x, y, y-x, -x, -y, x-y)
    total = int(x % d == 0 and y % d == 0)
    for k in range(6):
        a = forms[k]
        b = forms[k+1]
        u, v = (-a) % d, (-b) % d
        c = (r-1+u)//d
        total += c*(c-1)//2 + (u <= v)*c
        if (r-a) % d == 0:
            length = min(r, max(earlier-k*r, 0))
            total += (length+v)//d
    return total


def formula(n, mu, histogram=None):
    """Evaluate the proved finite sum, optionally checking each term."""
    r = ring(n)
    x, y = endpoint(n)
    earlier = n - 3*r*(r-1) - 1
    answer = 0
    for d in range(1, 2*r+1):
        c = residue_count(r, earlier, x, y, d)
        if histogram is not None:
            expected = sum(histogram[d::d])
            if c != expected:
                raise AssertionError((n, d, c, expected))
        answer += mu[d]*c
    if n and abs(answer - 6*n/pi**2) > r*(47+18*log(2*r)):
        raise AssertionError((n, "error estimate"))
    return answer


def iterative_spiral(nmax):
    yield (0, 0)
    for r in range(1, ring(nmax)+1):
        x, y = 0, -r
        for dx, dy in DIRECTIONS:
            for _ in range(r):
                x += dx
                y += dy
                yield (x, y)


def run():
    published = None
    if len(sys.argv) == 2:
        published = {}
        for row in Path(sys.argv[1]).read_text().splitlines():
            if row.strip() and not row.lstrip().startswith("#"):
                n, value = map(int, row.split())
                published[n] = value
    elif len(sys.argv) > 2:
        raise SystemExit("python3 spiral.py [local-b-file]")

    large = [10**6, 10**8, 10**10]
    mu = mobius(2*ring(max(large)))
    points = []
    result = []
    checks = 0
    for n, (x, y) in enumerate(iterative_spiral(DEPTH)):
        if n > DEPTH:
            break
        if (x, y) != endpoint(n):
            raise AssertionError(("endpoint", n, x, y))
        r = ring(n)
        histogram = [0] * (2*r+1)
        for a, b in points:
            histogram[gcd(x-a, y-b)] += 1
        if histogram[0]:
            raise AssertionError(("repeated point", n))
        direct = histogram[1] if n else 0
        computed = formula(n, mu, histogram)
        checks += 2*r
        if direct != computed:
            raise AssertionError(("count", n, direct, computed))
        if published is not None and published[n] != computed:
            raise AssertionError(("published", n, published[n], computed))
        result.append(direct)
        points.append((x, y))

    digest = sha256(",".join(map(str, result)).encode("ascii")).hexdigest()
    if digest != DIGEST:
        raise AssertionError(("b-file digest", digest))
    print(f"All {len(result):,} published terms match through n = {DEPTH:,}.")
    print(f"Checked {checks:,} residue counts against direct coordinate gcds.")
    print(f"The limiting fraction is 6/pi^2 = {6/pi**2:.10f}.")
    for n in large:
        value = formula(n, mu)
        print(f"a({n:,}) = {value:,}, fraction {value/n:.10f} (finite formula).")


if __name__ == "__main__":
    run()
