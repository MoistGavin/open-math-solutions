"""Independent grid enumeration and tests of the bijection for OEIS A403080.
Use python3 checks/square.py [path-to-b403080.txt]. Python 3.9+.
"""
from itertools import product
from math import factorial
from pathlib import Path
import sys

def formula(n):
    return factorial(n-1)*factorial(n+1) if n%2 else factorial(n)**2

def count_frontiers(n):
    """Place the first free cell's tile on the literal square grid.
    Keep only the best diagonal total per frontier, counting each tie.
    """
    w = 2*n
    states = {0:(0,1)}
    for pos in range(w*w):
        r,c = divmod(pos,w)
        moves = []
        if c+1 < w:
            moves.append((1,0))
        if r+1 < w:
            moves.append((w,0))
            if c+1 < w:
                moves.append((w+1,1))
        new = {}
        def push(mask, tall, multiplicity):
            a,b = new.get(mask,(-1,0))
            if tall >= a:
                new[mask] = (tall,multiplicity + (b if tall == a else 0))
        for mask,(tall,multiplicity) in states.items():
            if mask&1:
                push(mask>>1, tall, multiplicity)
            else:
                for gap,k in moves:
                    bit = 1<<gap
                    if not mask&bit:
                        push((mask|bit)>>1, tall+k, multiplicity)
        states = new
    return states[0]

def choices(n):
    for s in range(n):
        m = min(2*s+1,2*n-2*s-1)
        yield [(i,j) for i in range(m) for j in range(m+1)]

def construct(n, code):
    w = 2*n
    def cell(k,x):
        return (x+max(0,w-k), x+max(0,k-w))
    edges = []
    holes = set()
    for s,(i,j) in enumerate(code):
        k = 4*s+2
        a,b = (2*i,2*j-1) if i < j else (2*i+1,2*j)
        x = a-a%2 if k <= w else a+a%2
        y = b+b%2 if k < w else b-b%2
        for pair in [(cell(k-1,x),cell(k,a)),(cell(k,b),cell(k+1,y))]:
            edges.append(pair)
            holes.update(pair)
    for k in range(1,2*w):
        x = 0
        while x < min(k,2*w-k):
            if cell(k,x) in holes:
                x += 1
            else:
                edges.append((cell(k,x),cell(k,x+1)))
                x += 2
    return edges

def validate(n, edges):
    board = set(product(range(2*n), repeat=2))
    d = 0
    for (r,c),(u,v) in edges:
        board.remove((r,c))
        board.remove((u,v))
        diff = u-r, v-c
        if diff not in [(-1,0),(0,1),(1,1)]:
            raise ValueError("illegal edge")
        d += diff == (1,1)
    if board or d != 2*n*(n-1):
        raise ValueError("wrong coverage or diagonal count")

def check():
    for n in range(8):
        expected = (2*n*(n-1),formula(n))
        result = count_frontiers(n)
        if result != expected:
            raise ValueError((n,expected,result))
        print(f"{2*n} by {2*n}: maximum {result[0]}, matches {result[1]}")
        if n <= 5:
            seen = set()
            for code in product(*choices(n)):
                edges = construct(n,code)
                validate(n,edges)
                seen.add(tuple(sorted(edges)))
            if len(seen) != result[1]:
                raise ValueError("incorrect number of distinct outputs")
            print(f"  All {len(seen)} choices decoded and checked.")
    if len(sys.argv) > 1:
        table = [tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
                 if line.strip() and not line.startswith('#')]
        last = -1
        for n in range(11):
            last += n*(n-1)+1
            if table[last] != (last,formula(n)):
                raise ValueError((n, last, table[last]))
        print("All 11 conjectured last entries agree with the supplied OEIS table.")

if __name__ == '__main__':
    check()
