"""Direct rotation/reflection checks and an optional larger formula comparison."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys


def tally(n):
    """Count primitive words by rotation orbit and determine their axis type."""
    total, mirror, bead, gap = Counter(), Counter(), Counter(), Counter()
    mask = (1 << n) - 1
    # A mixed word minimal among rotations begins with zero and ends with one.
    for w in range(1, 1 << (n - 1), 2):
        t = w
        for _ in range(1, n):
            t = ((t << 1) & mask) | (t >> (n - 1))
            if t <= w:
                break
        else:
            x = format(w, '0%db' % n)
            a = x.count('1')
            k = a, n - a, x.count('01')
            total[k] += 1
            # A left shift t of the reversal sends i to n-1-t-i modulo n.
            y = x[::-1]
            shift = (y + y).find(x)
            if shift >= 0:
                mirror[k] += 1
                if n % 2 == 0:
                    (bead if shift % 2 == 1 else gap)[k] += 1
    return total, mirror, bead, gap


def check_doubled(h, m, ell, reflective, bead, gap):
    """Use only counts at half size on the right of each formula."""
    a, b, r = h
    epsilon = (r % 2) * (1 - a % 2 - b % 2)
    correction = int(any(v % 2 for v in h))
    assert bead - gap == r * m + epsilon * ell, h
    assert reflective == (a + b - r) * m - correction * ell, h
    assert 2 * bead == (a + b) * m + (epsilon - correction) * ell, h
    assert 2 * gap == (a + b - 2 * r) * m - (epsilon + correction) * ell, h
    assert bead - gap >= (r - 1) * m, h
    tied = a == b == r or (r == 1 and a % 2 == b % 2 == 1)
    assert (bead == gap) == tied, h
    if tied:
        assert bead == gap == ((a + b - 2) // 2 if r == 1 else 0), h


def triples(n):
    for a in range(1, n):
        b = n - a
        for r in range(1, min(a, b) + 1):
            yield a, b, r


def verify(limit=22):
    small = {}
    count = doubled = 0
    for n in range(2, limit + 1):
        total, mirror, bead, gap = tally(n)
        if n <= limit // 2:
            small[n] = total, mirror
        if n % 2:
            continue
        for a, b, r in triples(n):
            k = a, b, r
            count += 1
            assert bead[k] + gap[k] == mirror[k], k
            if r % 2:
                assert bead[k] - gap[k] == (-1)**(a + 1) * mirror[k], k
            elif a % 2:
                assert mirror[k] == 0, k
            else:
                doubled += 1
                m, ell = small[n // 2]
                h = a // 2, b // 2, r // 2
                check_doubled(h, m[h], ell[h], mirror[k], bead[k], gap[k])
    print(count, 'even-length triples passed through length', limit)
    print(doubled, 'of these are doubled triples')


def compare(directory, limit=40):
    """Compare the half-path and composition formulas in axes.py and check.py."""
    sys.path.insert(0, str(directory.resolve()))
    from axes import classify
    from check import predicted

    count = 0
    for n in range(2, limit + 1):
        for a, b, r in triples(n):
            ell, pairs = predicted(a, b, r)
            axes = classify(2 * a, 2 * b, 2 * r)
            check_doubled((a, b, r), ell + 2 * pairs, ell,
                          sum(axes.values()), axes[2], axes[0])
            count += 1
    print(count, 'formula comparisons passed through half length', limit)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run this check with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compare', type=Path,
                        help='optional directory containing axes.py and check.py')
    args = parser.parse_args()
    verify()
    if args.compare:
        compare(args.compare)
