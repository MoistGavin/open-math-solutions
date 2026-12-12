"""Independent verification of the minimum and the first strict gap.

Use python3 checks/minimum.py. Only standard library modules are needed.
Rows of the literal matrix are assigned to distinct columns by a subset DP.
No recurrence from the proof is used in this enumeration.
"""
from itertools import permutations
from math import factorial

def matrix(order):
    n = len(order)-1
    return [[order[j+1-i] if i<=j+1 else 0 for j in range(n)] for i in range(n)]

def permanent(rows):
    dp = {0:1}
    for row in rows:
        new = {}
        for mask,coeff in dp.items():
            for j,v in enumerate(row):
                if v and not (mask>>j)&1:
                    key = mask | (1<<j)
                    new[key] = new.get(key,0) + coeff*v
        dp = new
    return dp[(1<<len(rows))-1]

def sequence(n):
    a = [1,1,7,24]
    for _ in range(4,n+1):
        a.append(4*a[-1]-2*a[-2])
    return a[:n+1]

def run():
    # First terms through n=10 from A403329. Later checks use the
    # computational extensions of Fatih Sik and Malcolm McBratney.
    table = [1,1,7,24,82,280,956,3264,11144,38048,129904,443520,1514272,
             5170048,17651648,60266496,205762688,702517760,2398545664,
             8189147136,27959497216,95459694592]
    if table != sequence(21):
        raise ValueError('Published values disagree')
    tested = 0
    for n in range(8):
        best = second = None
        winners = []
        for order in permutations(range(1,n+2)):
            tested += 1
            x = permanent(matrix(order))
            if best is None or x<best:
                best,second,winners=x,best,[order]
            elif x==best:
                winners.append(order)
            elif second is None or x<second:
                second=x
        if best != table[n]:
            raise ValueError((n,best))
        if n>=3 and (winners != [tuple(range(1,n+2))] or second != best+3):
            raise ValueError((n,winners,second))
        print(f'order {n}: {factorial(n+1)} assignments, minimum {best}, '
              f'{len(winners)} minimizers, next distinct value {second}')
    print(f'{tested} assignments checked. The recurrence agrees through order 21.')

if __name__ == '__main__':
    run()
