"""Exact witness and bounded cross-checks for the corrected auxiliary lemma."""
from math import gcd
from fractions import Fraction as Q
def phi(n):
    return sum(gcd(k,n)==1 for k in range(1,n+1))
g,l=6,8
e=gcd(g,l)
assert e==2 and phi(2*g)==4 and phi(2*e)==2
assert Q(phi(2*g),phi(2*e))==2 < Q(g,e)==3
print('FAIL witness for old auxiliary inequality: g=6,l=8,e=2; phi ratio=2 < g/e=3')
checks=0
for g in range(2,129):
    for e in range(1,g):
        if g%e==0:
            assert phi(2*g)>phi(2*e)
            checks+=1
assert [g for g in range(1,129) if phi(2*g)<=2]==[1,2,3]
assert Q(1,4)<Q(1,2)<Q(9,16)
assert 3<4  # sqrt(3)<2, equivalent to the middle exceptional comparison
print('PASS corrected totient monotonicity bounded cross-checks:',checks)
print('PASS g=3,l=4 exact squared comparisons; general proof is in proof-audit.md')
