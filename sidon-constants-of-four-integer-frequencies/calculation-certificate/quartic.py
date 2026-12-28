"""Exact cubic arithmetic and outward-rounded enclosures for {0,1,2,4}.
No floating point or third-party packages. Run with assertions enabled.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import permutations

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

class K:
    """Q[Y]/(8Y^3+5Y^2-8Y+1)."""
    def __init__(self,a=0,b=0,c=0):
        self.v = a.v if isinstance(a,K) else tuple(map(F,(a,b,c)))
    def __add__(self,t):
        return K(*(a+b for a,b in zip(self.v,K(t).v)))
    __radd__ = __add__
    def __neg__(self):
        return K(*(-a for a in self.v))
    def __sub__(self,t):
        return self+-K(t)
    def __rsub__(self,t):
        return K(t)+-self
    def __mul__(self,t):
        v = [F(0)]*5
        for i,a in enumerate(self.v):
            for j,b in enumerate(K(t).v):
                v[i+j]+=a*b
        for j in (4,3):
            v[j-1]-=5*v[j]/8
            v[j-2]+=v[j]
            v[j-3]-=v[j]/8
        return K(*v[:3])
    __rmul__ = __mul__
    def __truediv__(self,t):
        return self*F(1,t)
    def __eq__(self,t):
        return self.v == K(t).v

def data(y):
    x = 8*y*y+7*y-7
    w = 4*y*y+5*y-3
    k = 4*(8*y*y+6*y-7)
    P = [1,2*x,-w,0,-y]
    Z = [1,x,k,x,1]
    W = 1+2*x+w+y
    Q = sum(v*v for v in P)+y*sum(v*v for v in Z)
    S = 4*(8*y*y+3*y+1)/9
    m = (8*y*y+5*y-6)/6
    return x,w,k,P,Z,W,Q,S,m

y = K(0,1)
x,w,k,P,Z,W,Q,S,m = data(y)
assert S*Q==W*W
assert 27*S*S*S-243*S*S+568*S-288==0
for h in range(1,5):
    assert sum(P[j]*P[j+h]+y*Z[j]*Z[j+h] for j in range(5-h))==0
M = [1,m,-x*m-k/2]
M.append(-m*(1+k)-x*(1+M[2]))
M.append(-1-x*m-k*M[2]-x*M[3])
spec=(0,1,2,4)
sign=(1,1,-1,-1)
for i,s in zip(spec,sign):
    assert W*sum(P[j]*M[abs(i-j)] for j in spec)==s*Q
print("PASS cubic identities, autocorrelations and moments")

# Fixed-denominator interval arithmetic with directed rounding.
D = 10**18
class I:
    def __init__(self,t):
        if isinstance(t,I):
            self.a,self.b=t.a,t.b
        else:
            assert isinstance(t,int)
            self.a=self.b=t*D
    @staticmethod
    def span(a,b):
        assert a<=b
        s=I(0)
        s.a,s.b=a,b
        return s
    def __add__(self,t):
        v=I(t)
        return I.span(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):
        return I.span(-self.b,-self.a)
    def __sub__(self,t):
        return self+-I(t)
    def __rsub__(self,t):
        return I(t)+-self
    def __mul__(self,t):
        v=I(t)
        p=[a*b for a in (self.a,self.b) for b in (v.a,v.b)]
        return I.span(min(p)//D,-(-max(p)//D))
    __rmul__=__mul__
    def __truediv__(self,t):
        v=I(t)
        assert v.a>0
        return self*I.span(D*D//v.b,-(-D*D//v.a))
    def sqrt(self):
        assert self.a>=0
        return I.span(isqrt(self.a*D),1+isqrt(self.b*D))
    def __lt__(self,t):
        return self.b<I(t).a
    def __gt__(self,t):
        return I(t).b<self.a

def complex_product(z,u):
    a,b=z
    c,d=u
    return a*c-b*d,a*d+b*c

def norm2(z):
    a,b=z
    return a*a+b*b

def quotient(z,u):
    a,b=u
    return tuple(t/norm2(u) for t in complex_product(z,(a,-b)))

def det(A):
    u,v=I(0),I(0)
    for p in permutations(range(len(A))):
        s=(-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
        z=(I(s),I(0))
        for row,i in zip(A,p):
            z=complex_product(z,row[i])
        u+=z[0]
        v+=z[1]
    return u,v

def inverse(A):
    d=det(A)
    def entry(i,j):
        a=[[x for k,x in enumerate(r) if k!=i] for l,r in enumerate(A) if l!=j]
        return quotient(tuple((-1)**(i+j)*v for v in det(a)),d)
    return [[entry(i,j) for j in range(len(A))] for i in range(len(A))]

def G(t):
    return ((8*t+5)*t-8)*t+1

lo,hi=6369205826664535,6369205826664536
assert G(F(lo,10**16))<0<G(F(hi,10**16))
y=I.span(lo*100,hi*100)
x,w,k,P,Z,W,Q,S,m=data(y)
assert x>0 and w>0 and Q>0
assert S.sqrt()*100000>165409 and S.sqrt()*1000<1655
u=(x*x-4*(k-2)).sqrt()
c1,c2=(-x-u)/4,(-x+u)/4
assert -1<c1<m<c2<1
roots=[(c,e*(1-c*c).sqrt()) for e in (1,-1) for c in (c1,c2)]
def power(z,j):
    a=(I(1),I(0))
    for _ in range(j):
        a=complex_product(a,z)
    return a
V=[[power(z,j) for z in roots] for j in spec]
B0=[(233,214),(-323,-7),(121,-228),(9,330)]
B=[[I(t)/1000 for t in row] for row in B0]
A=[[1,-2,1,0],[1,0,-2,1]]
for i in (0,1):
    for j in (0,1):
        assert sum(A[i][h]*B0[h][j] for h in range(4))==1000*(i==j)
assert all(10000*norm2(row)<34**2 for row in B)
for row in inverse(V):
    a=[(s*z[0],s*z[1]) for s,z in zip(sign,row)]
    t=tuple(sum(c) for c in zip(*a))
    R=[quotient(z,t) for z in a]
    for j,bound in [(0,1),(1,63)]:
        coeff=[sum(z[j]*v[i] for z,v in zip(R,B)) for i in (0,1)]
        assert 10000*norm2(coeff)<bound**2
    assert 100*sum(norm2(z).sqrt()*norm2(v) for z,v in zip(R,B))<54
E=[s*P[j] for j,s in zip(spec,sign)]
def gram(i,j):
    return 100*sum(t*z[i]*z[j] for t,z in zip(E,B))/Q.sqrt()-7*(i==j)
assert gram(0,0)>0 and gram(0,0)*gram(1,1)>gram(0,1)*gram(0,1)
print("PASS algebraic root, V inverse, four row bounds, and positive 2 by 2 Gram remainder")
