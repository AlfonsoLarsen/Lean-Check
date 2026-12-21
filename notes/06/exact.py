"""Exact arithmetic checks independent of Lean. Python 3.10 or newer."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

def prefix(d, places=50):
    # For n >= 4 and all d >= 2,
    # (d^(n+1)-(n+1)^2) - (d^n-n^2) >= 2^n-2n-1 >= 1.
    # The tail including n therefore lies in [0,2^(1+n^2-d^n)].
    s, k = F(0), 0
    while True:
        e=d**k-k*k
        if k>=4 and e>3*places+places+2:
            tail = F(1,2**(e-1))
            a = int(s*10**places)
            if a == int((s+tail)*10**places):
                text=str(a).zfill(places+1)
                return text[:-places]+'.'+text[-places:], k, e-1
        s+=F(2)**(-e)
        k+=1

for d in (2,3,4,5,6,10):
    dec,k,bits=prefix(d)
    print(f'd={d:2}  {dec}...    {k} terms    error <= 2^(-{bits})')

print('Exact identities for boundary cases')
for a in (F(1,2),F(-1,3),F(2,3)):
    for n in range(10):
        assert sum((1-a**(2**j))*a**(2**j) for j in range(n))==a-a**(2**n)
print('30 telescoping identities')
classes=[(2,0),(3,0),(4,1),(6,5),(12,7)]
def mult(k):return sum(k%p==t for p,t in classes)
assert {mult(i) for i in range(12)}=={1,2}
print('Multiplicity mod 12:',[mult(i) for i in range(12)])
for n in range(13):
    total=sum(F(1,2**(2**k))*mult(k) for k in range(n))
    parts=sum(F(1,2**(2**k)) for p,t in classes for k in range(t,n,p))
    assert total==parts
print('13 truncated covering sums, with equal final index')

# Exercise a mixed finite coefficient pick. At length D=3 exclude shorter
# representations and rivals whose sum of bases is at least the prescribed one.
bases=[2,3,4]
E=3
target=[(2,7),(3,5),(4,5)]
T=2+sum(d**n for d,n in target)
rays=[]
for b in bases:
    j=0
    while b**j<=T:
        rays.append((b,j))
        j+=1
seen=Counter()
for r in range(4):
    for terms in product(rays,repeat=r):
        if r==3 and sum(d for d,n in terms)<sum(d for d,n in target):continue
        e=T-sum(d**n for d,n in terms)
        if 0<=e<=E:seen[e,tuple(sorted(terms))]+=1
assert seen=={(2,tuple(target)):6}, seen
print(f'Unique mixed coefficient at {T}, all 6 permutations accounted for')
print('Kempner number and two mixed-family controls, 50 decimal places')
for d, weight in [(2,lambda h:0), (3,lambda h:h*h), (4,lambda h:h*h)]:
    k=9 if d==2 else (5 if d==3 else 4)
    s=sum(F(2)**(weight(h)-d**h) for h in range(k))
    bound=d**k-weight(k)-1
    cutoff=int(s*10**50)
    assert cutoff==int((s+F(1,2**bound))*10**50)
    print(f'd={d:2}  0.{cutoff:050d}...    {k} terms    error <= 2^(-{bound})')
