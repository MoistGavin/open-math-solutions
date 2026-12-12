"""Check a(n) and L(n) in hiccup_fast.py against the defining recurrence.

Run with Python 3.9 or newer. The default pass visits ten million gaps,
checking every term and prefix maximum through 100,000, every change in
the record, neighborhoods of all generation boundaries, and a regular
sample. A second pass uses very large indices and the local recurrence.
"""
import sys
from hiccup_fast import lookup, longest


def boundaries():
    # Iterate the generation recurrence independently of the cubic formula.
    z, d, r = 69, 9, 7
    while True:
        yield z+2
        z += (d+1)**2//4+r-8
        r, d = (r-1, d+1) if r else (d-1, d-1)


def direct(limit):
    if limit < 1:
        raise ValueError("Choose at least one gap.")
    seen = bytearray(2*limit+8)
    value, current, record = 3, 0, 0
    seen[value] = 1
    points = boundaries()
    boundary = next(points)
    checks = 0
    for n in range(limit+1):
        i = n+1
        if n:
            # The last few bytes stay zero, also handling negative offsets.
            unit = seen[i] if seen[i-5] else seen[i-2]
            value += 1 if unit else 2
            current = current+1 if unit else 0
            seen[value] = 1
        while i > boundary+3:
            boundary = next(points)
        new_record = current > record
        if new_record:
            record = current
        if (n <= 100000 or new_record or n % 997 == 0
                or abs(i-boundary) <= 3 or n == limit):
            result = lookup(i), longest(n)
            if result != (value, record):
                raise ValueError(("direct check", i, result, value, record))
            checks += 1
    print(f"{checks:,} term and run comparisons passed through {limit:,} gaps.")


def earlier(value, index):
    # Binary search for membership among terms 1 through index-1.
    left, right = 1, index
    while left < right:
        middle = (left+right)//2
        if lookup(middle) < value:
            left = middle+1
        else:
            right = middle
    return left < index and lookup(left) == value


def huge():
    checks = 0
    for p in (12, 18, 30, 60, 100):
        for offset in (-2, -1, 0, 1, 2):
            i = 10**p + offset
            choice = i if earlier(i-5, i) else i-2
            gap = 1 if earlier(choice, i) else 2
            if lookup(i)-lookup(i-1) != gap:
                raise ValueError(("large index gap", i, gap))
            checks += 1
    print(f"{checks} local recurrence checks passed at indices around powers through 10^100.")


if __name__ == "__main__":
    direct(int(sys.argv[1]) if sys.argv[1:] else 10**7)
    huge()
