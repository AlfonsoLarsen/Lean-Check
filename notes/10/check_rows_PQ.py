"""Exact, finite regression checks for the rational-ratio row theorem. Python 3.9+, no packages."""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, lcm, comb

# Pairs represent a+b*sqrt(5); the operations below stay in Z[sqrt(5)].
def mul(x, y):
    a,b = x
    c,d = y
    return (a*c+5*b*d, a*d+b*c)

def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])

def check_fib():
    f = [0,1]
    for _ in range(12*7*12):
        f.append(f[-1]+f[-2])
    one = (1,0)
    q = (51841,-23184)  # phi^(-24)
    assert mul(q,(51841,23184)) == one
    powers = [one]
    for _ in range(7*13):
        powers.append(mul(q,powers[-1]))
    for i in range(1,8):
        for j in range(2,13):
            a,b = f[12*i]**2, f[12*i*j]**2
            den = sub(one,powers[i*j])
            num = mul(sub(one,powers[i*(j-1)]),sub(one,powers[i*(j+1)]))
            assert mul((b-a,0),mul(den,den)) == mul((b,0),num)
    return 7*11

def data(P,Q,m):
    h,c = 1,m
    while c%Q==0:
        h,c = h+1,c//Q
    return h,c

def B(delta,d):
    return sum(i*b for i,b in delta.items() if d%i==0)

def triples(P,Q,M,delta,ns):
    m = min(i for i in delta if delta[i])
    h,c = data(P,Q,m)
    assert M>h
    w = c*P**h*Q**(M-1)
    assert w%Q**M
    H = defaultdict(int)
    first = None
    for j,n in enumerate(ns):
        s = P**j*Q**(M-j)
        if w%s:
            assert j==0 or j>h
            continue
        d = w//s
        if j>h:
            assert d<m and B(delta,d)==0
            continue
        assert 1<=j<=h and d==c*P**(h-j)*Q**(j-1)
        a = s*B(delta,d)
        if a and first is None:
            first = (c*Q**j,d*n,a)
        for k,b in [(-1,1),(0,-2),(1,1)]:
            H[d*(n+k)] += b*a
    mod,mid,a0 = first
    assert sum(v for e,v in H.items() if (e-mid)%mod==0)==-2*a0
    assert 0<len([v for v in H.values() if v])<=3*h
    return w,H

def logcoeff(P,Q,M,delta,ns,w,z):
    # Sum row by row without using B or H.
    total = F(0)
    for j,n in enumerate(ns):
        s = P**j*Q**(M-j)
        for i,b in delta.items():
            if w%(s*i)==0:
                d = w//s
                total += b*i*s*(z**(d*(n-1))-2*z**(d*n)+z**(d*(n+1)))
    return total

def check_selectors():
    count = 0
    for Q in range(2,13):
        for P in range(Q+1,2*Q+2):
            if gcd(P,Q)!=1:
                continue
            for m in [1,Q-1,Q,Q**2,2*Q**2, Q**3]:
                h,c = data(P,Q,m)
                delta = {c*P**(h-j)*Q**(j-1):(-1)**j*(j+2) for j in range(1,h+1)}
                D = lcm(P,Q,*delta)
                M = h+1
                bound = (1+D*(3*h-1))*c*P**h
                while bound*Q**(M-1)>=P**M:
                    M+=1
                for start in [2,3,7]:
                    ns = range(start,start+M)
                    w,H = triples(P,Q,M,delta,ns)
                    for b in range(3*h):
                        p = 1+D*b
                        assert p*w<P**M and p*w%Q**M
                        assert gcd(p,D)==1
                        for j in range(1,h+1):
                            d = w//(P**j*Q**(M-j))
                            assert B(delta,p*d)==B(delta,d)
                    count+=1
    return count

def check_cancellation():
    P,Q,M,z = 5,4,24,F(1,2)
    delta = {4:961,5:-450}
    ns = range(3,3+M)
    w,H = triples(P,Q,M,delta,ns)
    assert w==25*4**23
    for p in [1,21]:
        v = logcoeff(P,Q,M,delta,ns,p*w,z)
        assert v==sum(a*z**(p*e) for e,a in H.items())
        assert (v==0 if p==1 else v<0)
        t = 2**p
        assert v/w==F(1,t**20)*(961*(t**4+F(1,t**4)-2)-450*(t**5+F(1,t**5)-2))
        assert p*w<P**M and p*w%Q**M
    return w

def check_lean_selector():
    # The offset congruence used in Rows/CollisionFilter.lean.
    count = 0
    for P,Q in [(3,2),(4,3),(5,4),(7,6),(13,12)]:
        M = 8
        for m in range(1,M):
            w = m*P**m*Q**(M-m)
            assert w % Q**M
            for j in range(M):
                sj = P**j*Q**(M-j)
                if w%sj:
                    continue
                for v in range(2,9):
                    def selected(e):
                        return (e*Q**(M-j)*P**M+(Q-1)*v*P**(M-j)*w)%(Q*w)==0
                    for k in range(j,M):
                        sk = P**k*Q**(M-k)
                        if w%sk:
                            continue
                        d = w//sk
                        triple = [selected(d*(v+b)) for b in [-1,0,1]]
                        if k==j:
                            assert triple == [False,True,False]
                        else:
                            assert len(set(triple)) == 1
                        count+=1
    return count

def check_series():
    # Independently multiply the rational factors of U as truncated series.
    # Test U*(-X U'/U) = -X U' coefficient by coefficient.
    count = 0
    z = F(2,3)
    for P,Q,M in [(3,2,3),(4,3,2),(5,4,2),(7,6,2),(9,8,2)]:
        ns = list(range(2,M+2))
        delta = {1:1,2:-1,3:2}
        top = P**M-1
        U = [F(1)]+[F(0)]*top
        for j,n in enumerate(ns):
            s = P**j*Q**(M-j)
            for i,b in delta.items():
                r = i*s
                for k,t in [(-1,b),(0,-2*b),(1,b)]:
                    A = z**(i*(n+k))
                    for _ in range(abs(t)):
                        if t>0:
                            for e in range(top,r-1,-1):
                                U[e] -= A*U[e-r]
                        else:
                            for e in range(r,top+1):
                                U[e] += A*U[e-r]
        coeff = [F(0)]+[logcoeff(P,Q,M,delta,ns,w,z) for w in range(1,top+1)]
        for w in range(1,top+1):
            assert sum(U[w-j]*coeff[j] for j in range(1,w+1))==-w*U[w]
            count+=1
    return count

def check_degree():
    count = 0
    for P,Q in [(3,2),(5,4),(7,6),(13,12)]:
        for L in range(1,5):
            for M in range(1,4):
                n = Q**M
                for w in range(1,2*n+1):
                    assert ((w*P**L)%n==0)==(w%n==0)
                    count+=1
                # In n*y^(n-1)*(y-u) - (y^n-u^n), set y=u+e.
                # The constant and linear terms in e must vanish.
                assert n*comb(n-1,0)==comb(n,1)
                assert n*comb(n-1,1)-comb(n,2)==n*(n-1)//2
    return count

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    print("Fibonacci cross-products:",check_fib())
    print("Residue selectors and all candidate bounds:",check_selectors())
    print("Lean offset selector:",check_lean_selector())
    print("Independent series coefficients:",check_series())
    print("Forced cancellation at w =",check_cancellation(),", survives at 21w")
    print("Final divisibility comparisons:",check_degree())
