"""Check run-composition formulas against direct enumeration of binary words."""
from math import comb, gcd
from itertools import product
from collections import Counter

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def mu(n):
    sign=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:
                return 0
            sign=-sign
    return sign

def compositions(n,k):
    if k==0:
        return int(n==0)
    return comb(n-1,k-1) if n>=k else 0

def fixed(n,r,s):
    f=sum((2*i-s)%r==0 for i in range(r))
    p=(r-f)//2
    return sum(compositions(j,p)*compositions(n-2*j,f)
               for j in range(n//2+1))

def predicted(a,b,r):
    total=axes=0
    for d in divisors(gcd(a,b,r)):
        x,y,k=a//d,b//d,r//d
        total+=mu(d)*compositions(x,k)*compositions(y,k)
        axes+=mu(d)*d*sum(fixed(x,k,s)*fixed(y,k,s-1) for s in range(k))
    assert 0<=axes<=total and axes%r==0 and (total-axes)%(2*r)==0
    return axes//r,(total-axes)//(2*r)

def brute(n):
    counts=Counter()
    for w in product('01',repeat=n):
        w=''.join(w)
        if '1' not in w or '0' not in w:
            continue
        shifts=[w[i:]+w[:i] for i in range(1,n)]
        if w>=min(shifts):
            continue
        rev=w[::-1]
        mirror=min(rev[i:]+rev[:i] for i in range(n))
        if w<=mirror:
            counts[w.count('1'),w.count('0'),(w+w[0]).count('01'),w<mirror]+=1
    return counts

if __name__=='__main__':
    cases=0
    for n in range(2,17):
        counts=brute(n)
        for a in range(1,n):
            b=n-a
            for r in range(1,min(a,b)+1):
                actual=tuple(counts[a,b,r,c] for c in (False,True))
                assert predicted(a,b,r)==actual,(a,b,r,actual)
                cases+=1
    print(cases,'parameter triples passed')
    for t in [(6,6,3),(8,8,4),(4,4,2),(12,12,6)]:
        print(t,predicted(*t))
