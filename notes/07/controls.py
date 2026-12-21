"""Exact finite consistency checks. All arithmetic is integral or rational."""
from math import factorial, isqrt
from fractions import Fraction as F

def first(m,h):
    return 10**h if m == 1 else isqrt(10**h-1)+1

def width(m,h):
    return h*first(m,h)-sum(first(m,j) for j in range(h))

def U(m,h,n):
    r=10**h-1
    if m==1:
        return F(n,r)+F(1,r*r)
    return F(n*n,r)+F(2*n+1,r*r)+F(2,r**3)

def verify(m,stop):
    for h in range(1,stop+1):
        k=first(m,h)
        words=''.join(str(n**m) for n in range(1,k))
        assert len(words)==width(m,h)
        z=F(int(words),10**len(words))
        a=U(m,1,1)
        for j in range(1,h+1):
            eta=U(m,j+1,first(m,j))-U(m,j,first(m,j))
            assert -100 <= eta < 0
            assert ((10**j-1)*(10**(j+1)-1))**3 % eta.denominator == 0
            a+=eta/10**width(m,j)
        assert a-U(m,h+1,k)/10**width(m,h)==z
    print(f'm={m}, block identities up to h={stop}, last length={len(words)}')
    print(f'first 72 digits  0.{words[:72]}')

def control_slot(N,d):
    from collections import Counter
    A=[width(1,h) for h in range(4*N+1)]
    B=[width(2,h) for h in range(4*N+1)]
    def conv(a,b):
        c=Counter()
        for k,v in a.items():
            for n in b:
                c[k+n]+=v
        return c
    ntest=0
    seen=Counter()
    bpow=Counter({0:1})
    minsep=None
    for b in range(d+1):
        case=bpow.copy()
        for a in range(d-b+1):
            seen.update(case)
            f=sum(A[N:N+a])+sum(B[2*N+1:2*N+2*b:2])
            assert seen[f]==factorial(a)*factorial(b)
            if a+b>0:
                gap=min(abs(i-f) for i in seen if i!=f)
                if minsep is None or gap<minsep:
                    minsep=gap
                ntest+=1
            if a<d-b:
                case=conv(case,A)
        if b<d:
            bpow=conv(bpow,B)
    print(f'cut N={N}, degree<={d}: {ntest} leading pairs, min gap/scale={F(minsep,N*10**N)}')
verify(1,3)
verify(2,5)
digits=72
v=sum(10**(digits-factorial(j)) for j in range(1,5))
print('first 72 digits of L  0.'+str(v).zfill(digits))
assert factorial(5)==120
assert F(10,9)*F(1,10**120)<F(1,10**72)
for N in [3,5,8]:
    control_slot(N,3)
