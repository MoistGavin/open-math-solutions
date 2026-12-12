"""Compare the original A403092 recurrence with the exact hole-spacing rule.

Python 3.9 or newer. With no arguments, check the first ten million gaps.
Optionally supply the OEIS table as the first argument and a limit as the
second argument. The recursion uses a bytearray of 2 * limit + 8 bytes.
"""
import sys
from pathlib import Path


def pattern(r, d):
    """Successive distances between omissions in one generation."""
    yield r + 5
    yield from range(d, 9, -2)
    if d % 2:
        yield 5
    yield 4
    yield 3


def stages():
    z, r, d = 69, 7, 9
    while True:
        w = z + (d + 1)**2 // 4 + r - 8
        yield z, r, d, w
        if r:
            r, d = r - 1, d + 1
        else:
            r, d = d - 1, d - 1
        z = w


def check(limit, table=None):
    if limit < 100:
        raise ValueError("Choose at least 100 gaps.")
    expected = {}
    if table:
        for line in Path(table).read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                i, term = map(int, line.split())
                expected[i] = term
        if not expected or expected.get(1) != 3 or max(expected) > limit+1:
            raise ValueError("Empty, incorrect or too long OEIS table.")

    # Direct one-based construction. Keep the indices 0, -1, -2, -3
    # unmarked by using extra padding at the end of the bytearray.
    seen = bytearray(2*limit + 8)
    value = 3
    seen[value] = 1
    run = longest = 0
    checkpoint = 100
    state = stages()
    z, r, d, w = next(state)
    count = 0
    print("n  excess  longest  excess^3/n^2  longest^3/n")
    for n in range(1, limit+1):
        if n in expected and expected[n] != value:
            raise ValueError(("table entry", n, expected[n], value))
        if n == z+2:
            if value != w+1:
                raise ValueError(("anchor error", n, w, value))
            if not (d**3 <= 12*z + 8*d*d and 12*z <= d**3 + 8*d*d + 8*(d+r)**2):
                raise ValueError(("cubic error", z, r, d))
            count += 1
            z, r, d, w = next(state)
        extra = value-n
        k = n+1
        if (seen[k] if seen[k-5] else seen[k-2]):
            value += 1
            run += 1
            if run > longest:
                longest = run
        else:
            value += 2
            run = 0
        seen[value] = 1
        if n == checkpoint or n == limit:
            print(n, extra, longest, f"{extra**3/n**2:.9f}", f"{longest**3/n:.9f}")
            checkpoint *= 10
    if limit+1 in expected and expected[limit+1] != value:
        raise ValueError(("table entry", limit+1, expected[limit+1], value))
    if table:
        print(f"All {len(expected)} supplied OEIS terms agree.")

    # Compare each omission from 69 on. A mismatch also detects extra
    # omissions between two predicted ones.
    pos = 69
    if seen[pos]:
        raise ValueError("Expected 69 to be absent.")
    omissions = 1
    for z, r, d, w in stages():
        for gap in pattern(r, d):
            new = pos+gap
            observed = seen.find(b"\0", pos+1, value+1)
            if new > value:
                if observed != -1:
                    raise ValueError(("extra omission", observed))
                print(f"Checked {count} generation anchors and {omissions} omissions from 69 to {value}.")
                return
            if observed != new:
                raise ValueError(("omission", observed, new))
            pos = new
            omissions += 1
        if pos != w:
            raise ValueError(("extent", z, r, d, w, pos))


if __name__ == "__main__":
    check(int(sys.argv[2]) if len(sys.argv)>2 else 10**7,
          sys.argv[1] if len(sys.argv)>1 else None)
