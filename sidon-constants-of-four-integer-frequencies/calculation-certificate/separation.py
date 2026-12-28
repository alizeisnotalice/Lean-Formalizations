"""Exact checks of two optional strict lower bounds. Python standard library."""
from fractions import Fraction as F
from math import comb,isqrt
from itertools import product

def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c

def expand(cs,ns):
    # (1-it)^6 P((1+it)/(1-it))
    v=[[0,0] for _ in range(7)]
    powers=[(1,0),(0,1),(-1,0),(0,-1)]
    for z,n in zip(cs,ns):
        for i,j in product(range(n+1),range(7-n)):
            a,b=mul(z,powers[(i-j)%4])
            h=comb(n,i)*comb(6-n,j)
            v[i+j][0]+=h*a
            v[i+j][1]+=h*b
    sq=[0]*13
    for i,j in product(range(7),repeat=2):
        sq[i+j]+=v[i][0]*v[j][0]+v[i][1]*v[j][1]
    return sq

def trim(v):
    while v and not v[-1]:
        v.pop()
    return v

def neg_rem(a,b):
    a=list(a)
    while len(a)>=len(b):
        k=a[-1]/b[-1]
        j=len(a)-len(b)
        for i,t in enumerate(b):
            a[i+j]-=k*t
        trim(a)
    return [-x for x in a]

def variations(signs):
    return sum(u!=v for u,v in zip(signs,signs[1:]))

def check(ns,cs,t):
    h=sum(isqrt(a*a+b*b) for a,b in cs)
    v=[F(10**10*h*h*(comb(6,i//2) if i%2==0 else 0)-t*t*c)
       for i,c in enumerate(expand(cs,ns))]
    assert v[0]>0 and v[12]>0
    chain=[v,[i*v[i] for i in range(1,len(v))]]
    while True:
        rem=neg_rem(*chain[-2:])
        if not rem:
            break
        chain.append(rem)
    counts=[variations([f[-1]*s**(len(f)-1)>0 for f in chain]) for s in (-1,1)]
    assert counts[0]==counts[1]
    print(ns, "l1 >=",h,"Sturm at -inf,+inf",counts,"Sidon >", F(t,10**5))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check((0,1,3,6),[(297067,0),(141577,0),(-357080,-32847),(-200110,-32730)],141430)
    check((0,2,3,6),[(2200598,0),(565555,0),(1499447,4672827),(1823229,-1444898)],141550)
    assert F(141550,100000)*(1-F(36,10**6))*(1-F(8,10000))>F(141422,100000)
    assert F(141422,100000)**2>2
