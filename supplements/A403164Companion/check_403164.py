"""Independent checks for A403164. Run with python3 check_403164.py b403164.txt.

No third-party dependencies. The first enumeration generates every 123-avoider
by inserting a largest entry, then reads cycles without a length bound. A
separate decoder builds permutations using the proposed inverse construction.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys


def avoids(w):
    low = mid = float('inf')
    for t in w:
        if t > mid:
            return False
        if t > low:
            mid = t
        else:
            low = t
    return True


def avoiders(n):
    if n == 0:
        yield ()
        return
    for w in avoiders(n-1):
        for pos in range(n):
            if pos >= 2 and w[pos-2] < w[pos-1]:
                break
            yield w[:pos] + (n-1,) + w[pos:]


def increasing_cycles(w):
    seen = set()
    t = 0
    for a in range(len(w)):
        if a in seen:
            continue
        i, length = a, 1
        seen.add(a)
        while w[i] != a:
            if w[i] < i:
                return -1
            i = w[i]
            seen.add(i)
            length += 1
        t += length == 3
    return t


def cells(s):
    prescribed = [(2*i+1, 2*t-1) for i, t in enumerate(s)]
    allowed = {(i, j) for i in range(len(s)+1) for j in range(len(s)+1)
               if avoids([b for a, b in sorted(prescribed+[(2*i, 2*j)])])}
    return {z for z in allowed if z[::-1] in allowed}


def forest(trees, size):
    return trees * comb(2*size+trees, size) // (2*size+trees)


@lru_cache(None)
def corner(p, q, z):
    n = p+q+z
    words = []
    for w in avoiders(n):
        if tuple(i for i in w if i < p) != tuple(reversed(range(p))):
            continue
        tail = w[n-q:]
        if any(i < p for i in tail) or tail != tuple(sorted(tail, reverse=True)):
            continue
        words.append(w)
    assert len(words) == forest(p+q+1, z)
    return words


def cuts(indices, k):
    for chosen in combinations(indices, k):
        yield chosen, tuple(i for i in indices if i not in chosen)


def fill(gap_sizes, pattern):
    n = len(pattern) + sum(gap_sizes)
    w, gaps, labels = [None]*n, [], []
    start = 0
    for width in gap_sizes:
        gaps.append(tuple(range(start, start+width)))
        labels.append(start+width)
        start += width+1
    for source, dest in zip(labels, pattern):
        w[source] = labels[dest-1]
    return w, gaps


def decreasing(w, rows, cols):
    assert len(rows) == len(cols)
    for a, b in zip(rows, reversed(cols)):
        w[a], w[b] = b, a


def place(w, rows, cols, v):
    assert len(rows) == len(cols) == len(v)
    for a, j in zip(rows, v):
        b = cols[j]
        w[a], w[b] = b, a
    assert sorted(w) == list(range(len(w)))
    return tuple(w)


def shapes(n, t):
    # p, q, z for corner, i and j for the two middle cells, h and k diagonal.
    if n < 3*t:
        return
    for p, q, z, i, j in weak_compositions_upto((n-3*t)//2, 5):
        if t == 1 and (p*q or i or j):
            continue
        r = n-3*t-2*(p+q+z+i+j)
        for h in range(r+1):
            yield p, q, z, i, j, h, r-h


def weak_compositions_upto(n, length):
    if length == 0:
        yield ()
        return
    for head in range(n+1):
        for tail in weak_compositions_upto(n-head, length-1):
            yield (head,) + tail


def decode(n, t):
    for p, q, z, i, j, h, k in shapes(n, t):
        if t == 1:
            w, g = fill([p+z, q+h, p+k, q+z], [2,3,1])
            for (Y, H), (Xt, K), v in product(cuts(g[1], q), cuts(g[2], p), corner(p,q,z)):
                decreasing(w, H, H)
                decreasing(w, K, K)
                yield place(w, g[0]+Y, Xt+g[3], v)
        else:
            w, g = fill([p+z, q+i, h, i+j, k, j+p, q+z], [4,3,6,5,1,2])
            decreasing(w, g[2], g[2])
            decreasing(w, g[4], g[4])
            for (Y,P), (Pt,Q), (Qt,Xt), v in product(
                    cuts(g[1], q), cuts(g[3], i), cuts(g[5], j), corner(p,q,z)):
                decreasing(w, P, Pt)
                decreasing(w, Q, Qt)
                yield place(w, g[0]+Y, Xt+g[6], v)


def by_shapes(n, t):
    total = 0
    for p, q, z, i, j, h, k in shapes(n,t):
        ways = forest(p+q+1,z)
        if t == 1:
            ways *= comb(q+h,h)*comb(p+k,k)
        else:
            ways *= comb(p+j,p)*comb(q+i,q)*comb(i+j,i)
        total += ways
    return total


def by_series(n):
    involutions = comb(n,n//2)
    one = sum((1+(m>0))*forest(m+1,z)*comb(n-3-2*(m+z)+m+1,m+1)
              for m,z in weak_compositions_upto((n-3)//2,2))
    two = sum((n-6-2*(j+z)+1)*forest(3,z)*comb(2*j,j)
              for j,z in weak_compositions_upto((n-6)//2,2))
    return (involutions, one, two)


def oeis_formula(n):
    # F = (P/D - Q) / (2x(1-x)^2)
    def inv_d(k):
        return comb(k,k//2) if k >= 0 and k % 2 == 0 else 0
    p, q = [1,3,-2,-7], [1,1,2,-3]
    twice = sum((n+2-k)*(sum(b*inv_d(k-i) for i,b in enumerate(p))
                         - (q[k] if k < len(q) else 0)) for k in range(n+2))
    assert twice % 2 == 0
    return twice//2


def ballot_decode(n):
    # Enumerate all paths, marking positions in alternating end order.
    for mask in range(1 << n):
        height = 0
        marked = set()
        for j in range(n):
            down = (mask >> j) & 1
            height += 1 - 2*down
            if height < 0:
                break
            if j % 2 == 0 and down:
                marked.add(j//2)
            if j % 2 == 1 and not down:
                marked.add(n-1-j//2)
        else:
            w = [None] * n
            for part in [sorted(marked), sorted(set(range(n))-marked)]:
                for i, v in zip(part, reversed(part)):
                    w[i] = v
            assert marked == {i for i in range(n) if i + w[i] >= n}
            yield tuple(w)


def exhaustive(limit):
    for n in range(limit+1):
        actual = [set(),set(),set()]
        total = 0
        for w in avoiders(n):
            total += 1
            t = increasing_cycles(w)
            if t >= 0:
                actual[t].add(w)
        assert total == comb(2*n,n)//(n+1)
        assert tuple(map(len,actual)) == by_series(n)
        for t in (0,1,2):
            decoded = Counter(decode(n,t) if t else ballot_decode(n))
            assert all(c == 1 for c in decoded.values())
            assert decoded.keys() == actual[t], (n,t,decoded.keys() ^ actual[t])
        print(n, total, *map(len,actual), flush=True)


def main():
    assert __debug__, 'Assertions must be enabled'
    for pat, pairs in [([2,3,1],[(0,2),(0,3),(1,3),(1,1),(2,2)]),
                       ([4,3,6,5,1,2],[(0,5),(0,6),(1,6),(1,3),(3,5),(2,2),(4,4)])]:
        assert cells(pat) == set(pairs) | {(j,i) for i,j in pairs}
    for p,q,z in weak_compositions_upto(8,3):
        corner(p,q,z)
    print('All cell tests and 165 corner parameters through size 8 passed.')
    print('n Catalan involutions one-cycle two-cycles (counting only 3-cycles)')
    exhaustive(int(sys.argv[2]) if len(sys.argv)>2 else 14)
    print("Bijections in all three classes match the generated sets at every tested size.")
    for n in range(42):
        assert by_series(n)[1:] == (by_shapes(n,1),by_shapes(n,2)), n
    print('Raw decompositions and simplified series agree through size 41.')
    for n in range(151):
        assert sum(by_series(n)) == oeis_formula(n), n
    print('Conjectured series agrees through size 150.')
    if len(sys.argv)>1:
        table = {}
        for line in Path(sys.argv[1]).read_text().splitlines():
            if line.strip() and not line.lstrip().startswith('#'):
                n, v = map(int,line.split())
                assert n not in table
                table[n] = v
        assert set(range(42)) <= table.keys()
        assert all(sum(by_series(n)) == v for n,v in table.items())
        print(f'All {len(table)} table values agree.')


if __name__ == '__main__':
    main()
