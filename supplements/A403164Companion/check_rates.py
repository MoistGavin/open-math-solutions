"""Integer recurrence and distribution checks for the A403164 companion."""
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

from check_403164 import avoiders, increasing_cycles, by_series, oeis_formula


def recurrence(limit):
    """Yield all three class counts with two previous rows of state."""
    old, prev = (1, 0, 0), (1, 0, 0)
    for n in range(min(limit+1, 3)):
        yield (n if n else 1, 0, 0)
    prev = (2, 0, 0)
    central, cat = 2, 1
    for n in range(3, limit+1):
        m, odd = divmod(n, 2)
        if odd:
            second = m*cat
            one, two = central//2, 0
            assert central % 2 == 0
        else:
            assert ((m-2)*cat) % 2 == 0
            second = (5*m-6)*cat//2
            one, two = (m-2)*cat, (m-2)*cat//2
            central, rem = divmod((4*m-2)*central, m)
            assert rem == 0
            cat, rem = divmod(central, m+1)
            assert rem == 0
        current = tuple(2*a-b+c for a,b,c in zip(prev,old,(second-one-two, one, two)))
        assert min(current) >= 0 and second > 0
        assert current[0] == (central if not odd else (2*m+1)*cat)
        yield current
        old, prev = prev, current


def joint(limit):
    """Refine by (number of triangles, number of fixed points)."""
    one_zero = two_zero = prev = 0
    for n, (z, one, two) in enumerate(recurrence(limit)):
        c = Counter()
        if n == 0:
            c[0,0] = 1
        elif n % 2:
            one_zero += one - prev
            c[0,1], c[1,0], c[1,2], c[2,1] = z, one_zero, one-one_zero, two
            prev = two
        else:
            two_zero += two - prev
            c[0,0], c[0,2], c[1,1], c[2,0], c[2,2] = z//2, z//2, one, two_zero, two-two_zero
            prev = one
        assert min(c.values()) >= 0 and sum(c.values()) == z + one + two
        yield +c


def check(limit=14, large=10000):
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    table = dict(map(lambda line: map(int,line.split()),
                     (line for line in Path(__file__).with_name('b403164.txt').read_text().splitlines()
                      if line.strip() and not line.lstrip().startswith('#'))))
    for n, row in enumerate(recurrence(180)):
        if n in table:
            assert sum(row) == table[n]
        assert row == by_series(n) and sum(row) == oeis_formula(n)
    print('Every table value, the series and all three class recurrences agree through their tested ranges.')
    print('Series checked to n=180, table to n=41.')
    for n, expected in enumerate(joint(limit)):
        c = Counter()
        for w in avoiders(n):
            t = increasing_cycles(w)
            if t >= 0:
                c[t, sum(x == i for i,x in enumerate(w))] += 1
        assert c == expected, (n,c,expected)
    print('Direct enumeration agrees for the fixed-point and triangle refinement through n =',limit)
    for n, c in enumerate(joint(large)):
        if n >= large-1:
            total = sum(c.values())
            expected = ({(0,0):9,(0,2):9,(1,1):18,(2,0):4,(2,2):1} if n%2==0 else
                        {(0,1):9,(1,0):6,(1,2):3,(2,1):2})
            print('n =', n, 'relative frequencies by (triangles,fixed points)')
            assert c.keys() == expected.keys()
            den = sum(expected.values())
            for k,v in sorted(c.items()):
                actual = Fraction(v,total)
                target = Fraction(expected[k],den)
                print(k, f'{float(actual):.9f}', 'limit',target)
                assert abs(actual - target) < Fraction(2,n)
    print('Large-size numerical checks passed. The limiting argument is separate.')


if __name__ == '__main__':
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
