"""Independent finite arithmetic check for the weighted pentagonal series.

With a path argument, compare with Karan Sharma's table at
https://oeis.org/A403338/b403338.txt. No third-party packages required.
"""
import math
import sys
from pathlib import Path

def terms(r, n):
    """Divide formal series by subtracting earlier coefficients."""
    support = {}
    for k in range(-math.isqrt(2*n)-1, math.isqrt(2*n)+2):
        j = k*(3*k+1)//2
        if 0 < j <= n:
            support[j] = ((-1)**abs(k), (6*k+1)**(2*r))
    out = [1]
    for i in range(1, n+1):
        sign, weight = support.get(i, (0, 0))
        out.append(sign*weight - sum(s*out[i-j] for j,(s,_) in support.items() if j <= i))
    return out

def content(r):
    x, y = 24*r, 1
    for p in (2, 3):
        while x % p == 0:
            y *= p
            x //= p
    return y

def check():
    for r in range(1, 101):
        sample = terms(r, 256)[1:]
        g = math.gcd(*sample)
        if g % content(r):
            raise ValueError((r, g, content(r)))
        # The gcd of a finite prefix need not be the final gcd. Include
        # the coefficients of the numerator minus the denominator at
        # k = -r,...,r, which cover a polynomial of degree 2r.
        sparse = math.gcd(*[(6*k+1)**(2*r)-1 for k in range(-r, r+1)])
        if sparse != content(r):
            raise ValueError((r, sparse, content(r)))
    print("First 256 nonconstant coefficients, 100 even exponents from 2 to 200, divisibility verified. Sparse gcds agree.")
    early = terms(39, 260)[1:]
    print("For exponent 78 the gcd through index 256 is", math.gcd(*early[:256]),
          "and through 260 it is", math.gcd(*early))
    if len(sys.argv) > 1:
        rows = [tuple(map(int, ln.split())) for ln in Path(sys.argv[1]).read_text().splitlines()
                if ln.strip() and not ln.startswith('#')]
        if len(rows) < 10001:
            raise ValueError("incomplete OEIS table")
        got = list(enumerate(terms(6, len(rows)-1)))
        if got != rows:
            raise ValueError(next((x,y) for x,y in zip(got,rows) if x != y))
        print(f"All {len(rows)} entries agree with the supplied A403338 table.")

if __name__ == "__main__":
    check()
