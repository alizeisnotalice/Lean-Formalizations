"""Integer and Fraction checks for the nine finite exceptional spectra.
An atom (x,y,a,b) represents a point (x+iy)/D in the closed disk
and complex weight (a+ib)/D. No optimization routines are used here.
"""
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path

D = 10**8
SPECTRA = ['0124', '0125', '0135', '0235', '0126', '0136', '0236', '0237', '0138']
LIMIT = {s: F(1617,1000) for s in SPECTRA}
LIMIT['0124'] = F(165409,100000)
LIMIT['0237'] = LIMIT['0138'] = F(7,5)

def mul(a,b):
    x,y = a
    p,q = b
    return x*p-y*q, x*q+y*p

def unit(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))

def point(name,s,t,v):
    one = (F(1),F(0))
    z = unit(t)
    y = mul((s,0),unit(v))
    if name=='0124':
        return (one,z,(-1,0),mul((-1,0),y))
    return (one,z,y,one)

def ceiling(x):
    return -((-x.numerator)//x.denominator)

def vertex(name,s,t,v,atoms):
    """A moment error is bounded in l1, which also bounds l2."""
    assert 1 <= len(atoms) <= 12
    spec = tuple(map(int,name))
    b = [[0,0] for i in range(1+spec[-1])]
    cost = 0
    for x,y,a,c in atoms:
        assert all(type(k) is int for k in (x,y,a,c))
        assert x*x+y*y <= D*D
        cost += 1+isqrt(a*a+c*c)
        w = (a,c)
        for h in range(len(b)):
            b[h][0] += w[0]
            b[h][1] += w[1]
            w = mul(w,(x,y))
    value = F(cost,D)
    for n,goal in zip(spec,point(name,s,t,v)):
        value += sum(abs(F(b[n][i],D**(n+1))-goal[i]) for i in range(2))
    return F(ceiling(D*value),D)

def local(name,s,l,r,b,t):
    return name=='0124' and s==1 and 16*r*r+4*max(t*t,b*b)<=F(1,4)

def coverage(name,records):
    data = {}
    for s,i,j,k,atoms in records:
        assert s in [-1,1] and 0 <= k <= 14
        a,b = F(i,2**k),F(j,2**k)
        assert (s,a,b) not in data
        data[s,a,b] = vertex(name,s,a,b,atoms)
    hist = {}
    used = set()
    def box(s,a,b,k):
        assert k<=13
        h = F(1,2**k)
        if local(name,s,a,a+h,b,b+h):
            hist['local'] = hist.get('local',0)+1
            return
        corners = [(s,u,v) for u in (a,a+h) for v in (b,b+h)]
        # Each variable phase changes by at most 2h in its cell.
        # The two chord errors have joint Euclidean norm <= h^2/sqrt(2).
        if all(key in data and data[key]+F(71,100)*h*h<=LIMIT[name] for key in corners):
            hist[str(k)] = hist.get(str(k),0)+1
            used.update(corners)
            return
        for u in (a,a+h/2):
            for v in (b,b+h/2):
                box(s,u,v,k+1)
    for s in (1,-1):
        for b in (-1,0):
            box(s,F(0),F(b),0)
    print(name, 'certified upper', LIMIT[name], 'nodes', len(used), 'cells', dict(sorted(hist.items())))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = json.loads(Path(__file__).with_name('vertices.json').read_text())
    for name in SPECTRA:
        coverage(name,data[name])
    print("PASS all angular cells outside the analytic neighborhood")
