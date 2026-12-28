"""Reference algorithm for the exact Sidon constant of four integer frequencies.

Default: direct classes, otherwise contact system sizes.
--system M: print polynomial equations for M contacts, last variable T=1/S^2.
--eliminate: finite but potentially extremely expensive Groebner elimination
and root selection for a general input. No generic run time claim.
--grid N: independent rational two-sided certificate (N > H+1).
Python 3 and SymPy. No floating-point decisions.
"""
import argparse
from itertools import combinations, product
from math import gcd, lcm
from functools import lru_cache
from fractions import Fraction as F
import sympy as sp

def normalize(freq):
    if len(freq)!=4 or len(set(freq))!=4:
        raise ValueError("four distinct integers required")
    q=sorted(t-min(freq) for t in freq)
    n=tuple(t//gcd(*q) for t in q)
    return min(n,tuple(n[-1]-t for t in n[::-1]))

def direct(n):
    if n==(0,1,2,3):
        return "5/3"
    if n==(0,1,2,4):
        return "unique S in (165409/100000,1655/1000) with 27*S^6-243*S^4+568*S^2-288=0"
    if n==(0,1,3,4):
        return "(1+sqrt(5))/2"
    if any(j-i==k-j and j-i>=4 for i,j,k in combinations(n,3)):
        return "sqrt(2)"
    return None

def contact(n,m):
    if m<1 or m>min(6,n[3]):
        raise ValueError("bad contact count")
    T,U,V,Z,t=sp.symbols("T U V Z inv")
    r=sp.symbols('r1:4')
    w=(1-sum(r),*r)
    v=(1,1,U,V)
    z=sp.symbols("z0:"+str(m))
    lam=sp.symbols("b1:"+str(m))
    weights=(*lam,1-sum(lam))
    base=sum(w[i]*w[j]*v[i]*Z**(n[i]-n[j])/v[j]
             for i in range(4) for j in range(4))
    denom=U*V*Z**n[-1]
    value=sp.expand(denom*(base-T))
    zder=sp.expand(denom*Z*sp.diff(base,Z))
    grad=[sp.expand(denom*sp.diff(base,t0)) for t0 in r]
    grad += [sp.expand(denom*t0*sp.diff(base,t0)) for t0 in (U,V)]
    # Multiplying each contact's weight by its own denominator would
    # change the stationarity equation. The sum uses a common denominator.
    eq=[t*U*V*sp.prod(z)-1]
    for a in z:
        eq += [value.subs(Z,a),zder.subs(Z,a)]
    for term in grad:
        eq.append(sp.expand(sum(weight*term.subs(Z,a)*sp.prod(b**n[-1] for b in z if b!=a)
                                for a,weight in zip(z,weights))))
    variables=(t,*lam,*z,U,V,*r,T)
    assert len(eq)==len(variables)==2*m+6
    return variables,eq

def eliminant(n):
    T=sp.Symbol("T")
    factors=[T-1]
    for i,j,k in combinations(n,3):
        h=(k-i)//gcd(j-i,k-i)
        factors.append(sp.chebyshevt(h,2*T-1)+1)
    for m in range(2,min(6,n[-1])+1):
        var,eq=contact(n,m)
        basis=sp.groebner(eq,*var,order='lex',domain=sp.QQ)
        ans=[p.as_expr() for p in basis.polys if p.as_expr().free_symbols<={T}]
        if not ans:
            raise ArithmeticError("missing elimination polynomial")
        factors.append(ans[0])
    return sp.Poly(sp.prod(factors),T,domain=sp.QQ).sqf_part()

def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c

def circle(N):
    for s in (1,-1):
        for j in range(-N,N):
            yield (F(s*(N*N-j*j),N*N+j*j),F(s*2*N*j,N*N+j*j))

def integer_row(g):
    w=[a for x,y in g for a in (x,-y)]
    d=lcm(*(t.denominator for t in w))
    return tuple(int(x*d) for x in w),d

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def scaled_inverse(A):
    """Fraction-free Gauss-Jordan, returning W,d with A W = d I, d>0."""
    n=len(A)
    M=[list(r)+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    last=1
    for col in range(n):
        r=next(i for i in range(col,n) if M[i][col])
        M[col],M[r]=M[r],M[col]
        p=M[col][col]
        for i in range(n):
            if i!=col:
                t=M[i][col]
                M[i]=[(p*x-t*y)//last for x,y in zip(M[i],M[col])]
        last=p
    W=[[x if last>0 else -x for x in r[n:]] for r in M]
    return W,abs(last)

def support_function(rows,rhs):
    """Solve the finite dual LP in eight equations, using Bland's rule.
    The positive and negative of every atom are adjacent in 'rows'."""
    basis=[]
    for i in range(0,len(rows),2):
        if sp.Matrix([rows[j] for j in basis]+[rows[i]]).rank()>len(basis):
            basis.append(i)
        if len(basis)==8:
            break
    if len(basis)!=8:
        raise ArithmeticError("grid does not span coefficient space")
    @lru_cache(maxsize=20000)
    def step(B):
        W,d=scaled_inverse([rows[i] for i in B])
        costs=[rhs[i] for i in B]
        x=[dot(w,costs) for w in W]
        J=list(zip(*W))
        e=next((i for i,r in enumerate(rows) if dot(r,x)>d*rhs[i]),None)
        direction=[] if e is None else [dot(rows[e],w) for w in J]
        return J,x,d,e,direction
    def solve(target):
        c,t=target
        B=tuple(basis)
        J=step(B)[0]
        B=tuple(j if dot(c,w)>=0 else j^1 for j,w in zip(B,J))
        while True:
            J,x,d,e,h=step(B)
            lam=[dot(c,w) for w in J]
            if min(lam)<0:
                raise ArithmeticError("dual pivot lost feasibility")
            if e is None:
                basis[:]=B
                return F(dot(c,x),d*t)
            i=min((k for k,v in enumerate(h) if v>0),
                  key=lambda k:(F(lam[k],h[k]),B[k]))
            B=B[:i]+(e,)+B[i+1:]
    return solve

def grid(n,N):
    if N<=n[-1]+1:
        raise ValueError("need N > H+1")
    unit=list(circle(N))
    rows=[]
    rhs=[]
    for z in unit:
        p=[(F(1),F(0))]
        for _ in range(n[-1]):
            p.append(mul(p[-1],z))
        for omega in unit[:2*N]:
            row,d=integer_row(mul(omega,p[i]) for i in n)
            rows.extend([row,tuple(-x for x in row)])
            rhs.extend([d,d])
    one=(F(1),F(0))
    solve=support_function(rows,rhs)
    value=max(solve(integer_row([one,one,a,b])) for a,b in product(unit,repeat=2))
    lower=max(F(1),(1-F((n[-1]+1)**2,N*N))*value)
    upper=min(F(2),value/(1-F(1,2*N*N)))
    return lower,upper

def isolate(n,f):
    N=2*(n[-1]+1)
    while True:
        low,high=grid(n,N)
        L=1/(high*high)
        R=1/(low*low)
        if f.count_roots(sp.Rational(L),sp.Rational(R))==1:
            return L,R
        N*=2

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("freq",type=int,nargs=4)
    parser.add_argument("--grid",type=int)
    parser.add_argument("--system",type=int)
    parser.add_argument("--eliminate",action="store_true")
    args=parser.parse_args()
    n=normalize(args.freq)
    print("normalized",n)
    if args.system is not None:
        var,eq=contact(n,args.system)
        print(var)
        for p in eq:
            print(p)
    elif args.grid is not None:
        print("S enclosure",grid(n,args.grid))
    elif direct(n):
        print("S =",direct(n))
    elif args.eliminate:
        f=eliminant(n)
        print("T = 1/S^2 is a root of",f.as_expr(),flush=True)
        print("unique in",isolate(n,f))
    else:
        print("contacts, equations, variables",[(m,2*m+6,2*m+6) for m in range(2,min(6,n[-1])+1)])
        print("Use --system M for equations. Read the cost warning before --eliminate.")

if __name__=='__main__':
    main()
