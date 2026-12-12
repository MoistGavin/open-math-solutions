"""Classify primitive self-mirror necklaces by the number of fixed beads."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from check import divisors, mu, predicted

@lru_cache(None)
def paths(n,h):
    # h endpoints on beads, other vertices represent pairs of beads
    weights=[1]*int(h>0)+[2]*((n-h)//2)+[1]*int(h==2)
    states=Counter((v,v*weights[0],0) for v in (0,1))
    for weight in weights[1:]:
        nxt=Counter()
        for (v,a,r),count in states.items():
            for u in (0,1):
                nxt[u,a+weight*u,r+(u!=v)]+=count
        states=nxt
    result=Counter()
    for (_,a,r),count in states.items():
        result[a,r]+=count
    return result

def types(n):
    return (1,) if n%2 else (0,2)

def classify(a,b,r):
    n=a+b
    answer={}
    for h in types(n):
        total=0
        for d in divisors(gcd(a,b,r)):
            m=n//d
            total+=mu(d)*paths(m,1 if m%2 else h)[a//d,r//d]
        assert total>=0 and total%len(types(n))==0
        answer[h]=total//len(types(n))
    return answer

def direct(n):
    result=Counter()
    for bits in product('01',repeat=n):
        w=''.join(bits)
        if any(w[i:]+w[:i]<=w for i in range(1,n)):
            continue
        for s in range(n):
            if all(w[i]==w[(s-i)%n] for i in range(n)):
                h=sum((2*i-s)%n==0 for i in range(n))
                result[w.count('1'),(w+w[0]).count('01'),h]+=1
    return result

if __name__=='__main__':
    cases=large=0
    for n in range(2,41):
        if n<=16:
            counts=direct(n)
        for a in range(1,n):
            for r in range(1,min(a,n-a)+1):
                answer=classify(a,n-a,r)
                assert sum(answer.values())==predicted(a,n-a,r)[0]
                large+=1
                if n<=16:
                    assert answer=={h:counts[a,r,h] for h in types(n)}
                    cases+=1
    print(cases,'direct checks and',large,'aggregate checks passed')
    for t in [(8,8,4),(6,8,2),(6,6,2)]:
        print(t,classify(*t))
