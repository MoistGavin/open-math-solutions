"""Independent distance checks for OEIS A403005, A403066 and A403291.

Run with Python 3 and only its standard library. There are no network calls.
For each entry the SHA-256 digest covers the comma-separated decimal terms in
the %S, %T and %U lines, no spaces and no trailing newline. The source files
are the entries by James Baker under seq/A403 at the following snapshot.
https://github.com/oeis/oeisdata/tree/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc
"""

from hashlib import sha256
from itertools import product
from random import Random


# Entry, stack, root bilayer, number and digest of published terms, numerator.
CASES = [
    ("A403005", "ABAC", 1, 52,
     "07db7b6e399d0773680a7da148a17fc43171103141b8be08fc3339ade1297eef",
     [1, 2, 5, 4, 6, 6, 6, 4, 5, 2, 1]),
    ("A403066", "ABCACB", 0, 51,
     "1d98ff09f9f02339cf49c1d5d86209fc8bac535da42731092b5a8b9aab84c7a8",
     [1, 2, 5, 4, 6, 4, 6, 7, 6, 4, 6, 4, 5, 2, 1]),
    ("A403291", "ABCACB", 1, 51,
     "8f177edc7c5b1ba4ee866a1403ec74ea5352623e28aef2d8ddd8c416ed48f43e",
     [1, 2, 5, 5, 5, 5, 7, 3, 7, 5, 5, 5, 5, 2, 1]),
]


def same(left, right, description):
    if left != right:
        raise AssertionError((description, left, right))


def offsets(source, target):
    """Enumerate shortest planar vectors to the target triangular lattice."""
    metric = {(x, y): x*x + x*y + y*y for x, y in product(range(-3, 4), repeat=2)
              if (source + x) % 3 == (source + y) % 3 == target}
    minimum = min(metric.values())
    vectors = [v for v, length in metric.items() if length == minimum]
    same((minimum, len(vectors)), (3, 3), (source, target))
    return vectors


OFFSETS = {(i, j): offsets(i, j) for i, j in product(range(3), repeat=2) if i != j}


def bfs(label, k0, top, nmax, dx=0, dy=0):
    """Enumerate actual graph spheres with a global visited set."""
    start = (k0, label(k0) + 3*dx, label(k0) + 3*dy, top)
    seen = {start}
    layer = {start}
    counts = [1]
    for _ in range(nmax):
        nxt = set()
        for k, x, y, upper in layer:
            below = not upper
            nxt.add((k, x, y, below))
            j = k + (1 if upper else -1)
            for a, b in OFFSETS[label(k), label(j)]:
                nxt.add((j, x+a, y+b, below))
        layer = nxt - seen
        counts.append(len(layer))
        seen.update(layer)
    return counts


def products(label, k, direction, length):
    positive = 0
    result = [0]
    for m in range(1, length+1):
        j = k + direction
        positive += (label(j)-label(k)) % 3 == 1
        result.append(positive * (m-positive))
        k = j
    return result


def counts(label, k0, top, nmax):
    """Direct sign-count formula, with the two directions swapped on top."""
    direction = -1 if top else 1
    up = products(label, k0, direction, nmax//2)
    down = products(label, k0, -direction, (nmax+1)//2)
    result = [1]
    for n in range(1, nmax+1):
        m, odd = divmod(n, 2)
        base = 10*m*m + 2 + odd * (10*m + 2)
        result.append(base + up[m] + down[m+odd])
    return result


def check_polynomial(values, p, numerator):
    # Multiply by (1-X)^2 (1-X^p), using zeros for negative indices.
    diff = [values[0]] + [b-a for a, b in zip(values, values[1:])]
    second = [diff[0]] + [b-a for a, b in zip(diff, diff[1:])]
    reduced = [b-a for a, b in zip([0]*p + second, second)]
    same(reduced[:p+3], numerator, "numerator coefficients")
    same(sum(abs(x) for x in reduced[p+3:]), 0, "recurrence tail")


def run():
    depth = 64
    nmax = 10000
    reference = {}
    for entry, letters, k0, size, digest, numerator in CASES:
        stack = ["ABC".index(ch) for ch in letters]

        def label(k):
            return stack[k % len(stack)]

        direct = bfs(label, k0, False, depth)
        decimal = ",".join(map(str, direct[:size]))
        same(sha256(decimal.encode("ascii")).hexdigest(), digest, entry)
        formula = counts(label, k0, False, nmax)
        same(direct, formula[:depth+1], (entry, "BFS"))
        p = 2 * len(stack)
        b = len(stack)//2
        for n in range(1, nmax-p+1):
            same(formula[n+p]-formula[n], 21*b*(n+2*b), (entry, n))
        check_polynomial(formula, p, numerator)
        reference[entry] = direct
        print(f"{entry} matched all {size} published values and BFS through {depth} "
              f"and passed shift and generating function checks through {nmax}.")

    sites = 0
    for letters in ("ABAC", "ABCACB"):
        stack = ["ABC".index(ch) for ch in letters]

        def label(k):
            return stack[k % len(stack)]

        def is_hex(k):
            return label(k-1) == label(k+1)

        for k, top in product(range(-len(stack), 0), [False, True]):
            direct = bfs(label, k, top, 24, dx=k, dy=3)
            same(direct, counts(label, k, top, 24), (letters, k, top))
            if is_hex(k):
                entry = "A403005" if letters == "ABAC" else "A403066"
            elif letters == "ABCACB" and is_hex(k + (1 if top else -1)):
                entry = "A403291"
            else:
                continue
            same(direct, reference[entry][:25], (entry, k, top))
            sites += 1
    same(sites, 12, "number of named atom classes in one period of each stack")
    print("All 20 root positions and orientations in the two periods passed through 24.")

    rng = Random(403291)
    for i in range(32):
        labels = {0: rng.randrange(3)}
        for step in (-1, 1):
            for j in range(1, 24):
                labels[j*step] = (labels[(j-1)*step] + rng.choice([1, 2])) % 3
        top = bool(i % 2)
        label = labels.__getitem__
        direct = bfs(label, 0, top, 22, dx=i, dy=-i)
        same(direct, counts(label, 0, top, 22), ("random window", i))
    print("All 32 random finite windows passed BFS through distance 22.")


if __name__ == "__main__":
    run()
