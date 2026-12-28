"""Finite part of the four-frequency reduction. Uses only integer arithmetic."""
from math import gcd
from fractions import Fraction as F
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def short_rows(length):
    h = length//2
    for a,b,c in product(range(-h,h+1),repeat=3):
        k=(a,b,c,-a-b-c)
        if sum(map(abs,k))==length and next(t for t in k if t)>0:
            yield k

def width(n,k):
    return min(F(2*(max(n[:i]+n[i+1:])-min(n[:i]+n[i+1:])),abs(t))
               for i,t in enumerate(k) if t)

def exceptional():
    rows = {m:list(short_rows(m)) for m in (4,6,8)}
    groups = {'repeat':[], 'distinct':[]}
    for h in range(3,20):
        for a,b in combinations(range(1,h),2):
            if a+b>h or gcd(a,b,h)!=1:
                continue
            n=(0,a,b,h)
            for m in (4,6,8):
                hits=[k for k in rows[m] if sum(i*j for i,j in zip(n,k))==0]
                if not hits:
                    continue
                if m==4 and max(width(n,k) for k in hits)<7:
                    groups['repeat'].append(n)
                if m>4 and max(width(n,k) for k in hits)<{6:F(28,5),8:F(24,5)}[m]:
                    groups['distinct'].append(n)
                break
    return groups

if __name__=='__main__':
    groups=exceptional()
    assert groups['repeat']==[(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,2,5),(0,1,3,5),(0,2,3,5),(0,1,2,6),(0,1,3,6),(0,2,3,6)]
    assert groups['distinct']==[(0,2,3,7),(0,1,3,8)]
    for k,v in groups.items():
        print(k, v)
    for c,d in [(F(866,1000),F(28,5)),(F(923,1000),F(24,5)),(F(95,100),F(5))]:
        assert c-F(22,7)**2/(2*d*d)>F(7072,10000)
    print('PASS finite reduction')
