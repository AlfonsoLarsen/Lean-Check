"""Controles exactos independientes de Lean. Python 3.10+ sin dependencias."""
from fractions import Fraction as F
from math import prod

digits=60
def show(label,lo,hi):
    assert 0<lo<=hi and (hi-lo)<F(1,10**70)
    scale=10**digits
    a,b=int(lo*scale),int(hi*scale)
    assert a==b
    print(label,f"{a//scale}.{a%scale:0{digits}d}", "width < 10^-70")
def f(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a
def u(k):return 3**k//2**k
# Only indices with k>=2 are used in the sums.
end=15
ns=[u(k) for k in range(2,end)]
N=u(end)
X=[F(1,2**n) for n in ns]
Q=F(2,2**N)  # sum_{n>=N} 2^(-n)
# product_{i}(1+x_i) <= 1/(1-sum_i x_i) for a positive tail of mass <1
P=prod(1+x for x in X)
show('Producto k>=2',P,P/(1-Q))
show('Producto k>=0',P*F(9,4),P*F(9,4)/(1-Q))
M=sum(F(1,2**n+(i%3+1)) for i,n in enumerate(ns))
show('Lambert, 1/2/3 ciclico',M,M+Q)
# F_n >= 2^((n-2)/2), n>=2, so each neighboring reciprocal is <=4*2^(-n)
V=sum(F(1,f(n)*f(u(k+1))) for k,n in enumerate(ns,2))
show('Vecinos Fibonacci',V,V+4*Q)
# sum x_i * prod_{j<i} (1+x_j^2). Every prefix is <= 1/(1-sum_{n>=2}4^-n) = 12/11
A=sum(x*prod(1+y*y for y in X[:k]) for k,x in enumerate(X))
show('Anidada cuadratica',A,A+Q*F(12,11))
# Two independent exact telescoping checks with the final boundary included.
n=2;v=F(0);w=F(0)
for _ in range(16):
    m=3*n//2
    x,y=F(1,2**n),F(1,2**m)
    a=x*x-(1+n%2)*x**3
    b=x**6-y**6+(y**2-x**3)*(y**2-2*x**3)
    assert a==x*x-y*y and b==x**6-y**6
    v+=a;w+=b;n=m
assert v+y*y==F(1,16) and w+y**6==F(1,4096)
print("Mascaras y vecino cerrado con resto exacto:",v+y*y,w+y**6)
