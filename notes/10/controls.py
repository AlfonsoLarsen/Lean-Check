"""Exact checks of finite row identities.
Standard library only. The proof of independence is in Lean.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod, isqrt
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O")
counts = Counter()
def check(label, ok):
    assert ok, label
    counts[label] += 1

def lucas(p, n):
    u, v, w, z = 0, 1, 2, p
    for _ in range(n):
        yield u, w
        u, v, w, z = v, p*v+u, z, p*z+w
FIB, LUC = zip(*lucas(1, 5500))
def f(i, j):
    return 1-F(FIB[12*i], FIB[12*i*j])**2

# Elements a+b*sqrt(5) with rational coordinates.
class K:
    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)
    @staticmethod
    def lift(x):
        return x if isinstance(x,K) else K(x)
    def __add__(self, y):
        y=self.lift(y)
        return K(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):
        return K(-self.a,-self.b)
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        y=self.lift(y)
        return K(self.a*y.a+5*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def inv(self):
        norm=self.a**2-5*self.b**2
        return K(self.a/norm,-self.b/norm)
    def __truediv__(self,y):
        return self*self.lift(y).inv()
    def __rtruediv__(self,y):
        return self.inv()*y
    def __pow__(self,n):
        if n<0: return self.inv()**(-n)
        ans, x=K(1), self
        while n:
            if n%2: ans=ans*x
            n//=2
            if n: x=x*x
        return ans
    def __eq__(self,y):
        y=self.lift(y)
        return self.a==y.a and self.b==y.b
    def positive(self):
        a,b=self.a,self.b
        if b==0: return a>0
        if b>0: return a>=0 or 5*b*b>a*a
        return a>0 and a*a>5*b*b
t=K(-1,1)/2
q=t**24
check("base and conjugate", q+q**-1==103682 and (F(1,2**16)-q).positive()
      and (q-F(1,2**17)).positive())
@lru_cache(None)
def Q(n): return q**n
def H(n): return 1-Q(n)
for i in range(1,8):
    a=Q(i)
    check("mask derivative", 2-a-1/a==-5*FIB[12*i]**2)
    for j in range(2,11):
        X=Q(i*j)
        check("row and mask", (1-X/a)*(1-X*a)/(1-X)**2==f(i,j)
              and Q(i*(j-1))*H(i)**2/H(i*j)**2==1-f(i,j))
check("first cell", f(2,2)==F(10749957123,10749957124))
# The exact rational correction for columns before the diagonal.
u = [3**k // 2**k for k in range(2, 9)]
assert u == [2,3,5,7,11,17,25]
for i in range(1,16):
    correction = prod(f(min(i,j),max(i,j))/f(i,j) for j in u if j<i)
    check("corner correction", correction*prod(f(i,j) for j in u) ==
          prod(f(min(i,j),max(i,j)) for j in u))
check("asymmetric collision",2*9==3*6)
# Logarithmic derivative and repeated exponents.
for m in range(1,33):
    for i in (1,2,3,4,6):
        c=Q(i)+Q(-i)-2
        coeff=lambda j: 1 if j==0 else (-c*(j//i) if j%i==0 else 0)
        check("formal logarithmic derivative",m*coeff(m)==
              sum(-i*(Q(a)+Q(-a)-2)*coeff(m-a) for a in range(i,m+1,i)))
def v2(n): return (n&-n).bit_length()-1
def collision_test(m,offsets):
    j0=v2(m)
    v=m*3**j0//2**j0
    ms=[v]
    while ms[-1]%3==0: ms.append(ms[-1]*2//3)
    P=Counter()
    for j,w in enumerate(ms):
        u=(3**(j+5)//2**(j+5))+offsets[j%len(offsets)]
        d=(-1)**j*(j+1)
        P[w*(u-1)]+=d
        P[w*(u+1)]+=d
        P[w*u]-=2*d
    check("row collision, evaluation at -1",abs(sum(vv*(-1)**e for e,vv in P.items()))==4)
for m in range(1,101):
    for off in [(0,),(0,1),(-1,1,0)]: collision_test(m,off)

# Dyadic selector on triples of exponents, as in Rows/CollisionFilter.lean.
for M in range(2, 15):
    tick = lambda j: 3**j * 2**(M-j)
    for j in range(M):
        for w in [tick(j)*6, tick(j)*3**(M-j), tick(j)*2**j]:
            select = lambda n: int((n * 2**(M-j) * 3**M) % (2*w) == 0)
            for k in range(j, M):
                d, rem = divmod(w, tick(k))
                if rem:
                    continue
                for v in (2, 3, 6, 13):
                    a, b, c = [select(d*(v+l)) for l in (-1,0,1)]
                    check("dyadic selector", a-2*b+c == (0 if k>j else (-2 if v%2==0 else 2)))
for name, count in counts.items():
    print(count, name)
print("Total", sum(counts.values()))
