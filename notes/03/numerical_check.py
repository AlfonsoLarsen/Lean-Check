"""An exact rational enclosure. Python 3.10+ and its standard library."""
from fractions import Fraction as Q

def term(n: int) -> Q:
    x = Q(1, 2**n)
    return x*x*(1-x)/(1+x*x)

def truncate(x: Q, places: int) -> str:
    p = 10**places
    t = (x.numerator * p)//x.denominator
    return f"{t//p}.{t%p:0{places}d}"

# k=2,...,11. The next exponent is floor((3/2)^12)=129.
u = [3**k // 2**k for k in range(2,13)]
assert all(n<m for n,m in zip(u,u[1:])) and u[-1]==129
assert 3*u[0]==2*u[1] and 3*u[1]!=2*u[2]
lower = sum((term(n) for n in u[:-1]), Q(0))
# All summands are positive and < 4^{-n}, and all exponents are distinct.
err = Q(4,3*4**u[-1])
upper = lower+err
assert truncate(lower,72)==truncate(upper,72)
print("Example f(X)=X^2*(1-X)/(1+X^2), alpha=1/2")
print("Included indices:",u[:-1])
print("First excluded index:",u[-1])
print("Lower bound:",lower)
print("Upper bound:",upper)
print("Width:",err)
print("First 72 decimals:",truncate(lower,72))
# Separate exact check of the moving-mask example with its telescoping tail.
n = 2
s = Q(0)
for _ in range(14):
    x = Q(1,2**n)
    z = x*x-(1+n%2)*x**3
    m = 3*n//2
    assert z==Q(1,4**n)-Q(1,4**m)
    n = m
    s += z
assert s+Q(1,4**n)==Q(1,16)
print("Moving-mask identity with exact tail:",s+Q(1,4**n))
