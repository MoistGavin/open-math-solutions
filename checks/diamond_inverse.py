"""Compare the inverse count to all oriented sign windows through radius 16."""
from itertools import product
from collections import Counter


def profile(u,d):
    def products(word):
        pos=0
        values=[0]
        for k,x in enumerate(word,1):
            pos+=x
            values.append(pos*(k-pos))
        return values
    up,down=products(u),products(d)
    v=[1]
    for k in range(1,len(u)+len(d)+1):
        m,t=divmod(k,2)
        v.append(10*m*m+10*m*t+2+2*t+up[m]+down[m+t])
    return tuple(v)


def free(word):
    a=b=0
    for x in word:
        b+=a==0
        a+=2*x-1
    return b


def check(radius):
    counts=Counter()
    answers={}
    for word in product((0,1),repeat=radius):
        k=radius//2
        a,b=word[:k],word[k:]
        shell=profile(a,b)
        counts[shell]+=1
        predicted=2**(free(a)+free(b))
        if answers.setdefault(shell,predicted)!=predicted:
            raise AssertionError((radius,word,answers[shell],predicted))
    if counts!=answers:
        raise AssertionError(radius)
    return sum(counts.values()),len(counts)


if __name__=='__main__':
    v=[check(i) for i in range(17)]
    print('Checked',sum(t[0] for t in v),'windows and',sum(t[1] for t in v),'profiles.')
