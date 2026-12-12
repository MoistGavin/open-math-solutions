"""Exact checks of the recurrences for A137644, A137637 and A137634.

Python 3.9+. With no arguments, test direct sums through n = 100.
Optional arguments are the OEIS b-files for A137644 and A137637, in order.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import sys


def weighted(n, v=1):
    """The A137644 binomial sum weighted by v**k."""
    return sum(v**k*comb(n+k, k)*comb(n+k, n-k) for k in range(n+1))


def row(n, d=2):
    """Row d of A137634. Row 2 is A137637."""
    return sum(comb(2*k+d, k)*comb(2*k+d, n-k) for k in range(n+1))


def original_a(n):
    return (45*n*(n-1), -2*(157*n-66)*(n-1), 12*(-3*n*n+21*n-26),
            -2*(14*n+3)*(n-2), -4*(2*n-5)*(n-3))


def original_b(n):
    return (-(n+2)*(73*n-24), 2*(70*n*n+184*n+211), 1113*n*n+126*n+604,
            4*(456*n*n-525*n+122), 4*(310*n*n-696*n+291), 2*(79*n-63)*(2*n-5))


def shorter_a(n):
    return (-5*n*(n-1)*(70*n-113), 24*(n-1)*(105*n*n-222*n+86),
            4*(n-1)*(-70*n*n+183*n-122), 2*(n-2)*(2*n-3)*(70*n-43))


def shorter_b(n):
    return (-(n+2)*(n**3-6*n*n+15*n-6), 3*n**4-15*n**3+29*n*n+23*n+32,
            12*n**4-54*n**3+86*n*n+92*n+4, 12*n**4-54*n**3+102*n*n+2*n-46,
            2*(2*n-3)*(n**3-3*n*n+6*n+4))


def weighted_coefficients(n, v):
    return (
        -n*(n-1)*(v+4)*((54+16*v)*n-(87+26*v)),
        (n-1)*(546-1368*n+648*n*n + (1032-2688*n+1272*n*n)*v
               + (434-1136*n+536*n*n)*v**2 + (52-136*n+64*n*n)*v**3),
        942-2676*n+2340*n*n-648*n**3 + (-282+936*n-864*n*n+240*n**3)*v
        + (-172+520*n-464*n*n+128*n**3)*v**2,
        (n-2)*(2*n-3)*(108*n-66+(32*n-20)*v),
    )


def row_coefficients(n, d):
    t = 2*n+d
    m = n*(n+d)
    return (-(t-1)*m, 2*(t**3-1)-6*t*m, 6*t**3-12*t*t+10*t+8-9*(t+1)*m,
            6*t**3-36*t*t+38*t+52, 4*t**3-32*t*t+44*t+68, (t+1)*(t-4)*(t-7))


def check_identity(tag, values, coeffs, first):
    for n in range(first, len(values)):
        if sum(c*values[n-j] for j, c in enumerate(coeffs(n))) != 0:
            raise ArithmeticError((tag, n))


def generate(coeffs, initial, length):
    """Generate integer terms using the requested recurrence and exact division."""
    values = list(initial)
    while len(values) < length:
        n = len(values)
        c = coeffs(n)
        value, remainder = divmod(-sum(c[j]*values[-j] for j in range(1, len(c))), c[0])
        if remainder:
            raise ArithmeticError(("nonintegral term", n))
        values.append(value)
    return values[:length]


def test_equation(values, coeffs, u, v, w, defect):
    """Expand p F'' + q F' + r F coefficientwise, including the initial terms."""
    for n in range(len(values)):
        residual = 0
        for i in range(min(n+1, len(u))):
            j = n-i
            factor = u[i]*j*(j-1) + v[i]*j + w[i]
            if factor != coeffs(n)[i]:
                raise ArithmeticError(("differential coefficient", n, i))
            residual += factor*values[j]
        if residual != (defect if n < 2 else 0):
            raise ArithmeticError(("differential equation", n, residual))


def test_direct():
    a = [weighted(n) for n in range(101)]
    b = [row(n) for n in range(101)]
    test_equation(a, original_a, (45,-314,-36,-28,-8), (0,-496,72,-146,-28),
                  (0,0,48,-90,-12), 0)
    test_equation(b, original_b, (-73,140,1113,1824,1240,316), (-195,788,5691,10668,8376,2434),
                  (48,930,5308,10604,9868,3320), 48)
    print("Both generating-function equations match in degrees 0 through 100.")
    check_identity("A137644 original", a, original_a, 4)
    check_identity("A137644 shorter", a, shorter_a, 3)
    check_identity("A137637 original", b, original_b, 5)
    check_identity("A137637 shorter", b, shorter_b, 4)
    print("Both original and both shorter recurrences match direct sums through n = 100.")
    weights = (-4, -2, -1, 0, Fraction(1, 2), 1, 2, 3)
    for v in weights:
        values = [weighted(n, v) for n in range(101)]
        check_identity(("weight", v), values, lambda n: weighted_coefficients(n, v), 3)
    for d in range(17):
        values = [row(n, d) for n in range(101)]
        check_identity(("row", d), values, lambda n: row_coefficients(n, d), 5)
    print("Eight rational weights and rows 0 through 16 match direct sums through n = 100.")


def check_table(name, path, direct, tests):
    expected = {}
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            i, x = map(int, line.split())
            expected[i] = x
    if not expected or set(expected) != set(range(max(expected)+1)):
        raise ValueError(("empty or incomplete table", path))
    for coeffs, order in tests:
        initial = [direct(n) for n in range(order)]
        values = generate(coeffs, initial, len(expected))
        for i, x in expected.items():
            if values[i] != x:
                raise ArithmeticError((name, coeffs.__name__, i, values[i], x))
    print(f"{name} matches all {len(expected)} supplied terms with each recurrence.")


if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        raise SystemExit("Usage: python3 mathar.py [b137644.txt b137637.txt]")
    test_direct()
    if len(sys.argv) == 3:
        check_table("A137644", sys.argv[1], weighted, ((original_a, 4), (shorter_a, 3)))
        check_table("A137637", sys.argv[2], row, ((original_b, 5), (shorter_b, 4)))
