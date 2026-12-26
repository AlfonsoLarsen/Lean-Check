"""Reproduce the finite decimal example by exact arithmetic in Python 3.

This script is independent of Lean. Only the Lean proof establishes the theorem.
Run from the project directory with python3 check_pair.py.
"""
from fractions import Fraction as Q
from itertools import count, product
from math import ceil, isqrt
from pathlib import Path


def ensure(condition, label):
    if not condition:
        raise ValueError(label)


b, D, r = 10, 2, 2
polys = [(Q(0), Q(0), Q(1)), (Q(0), Q(1, 2), Q(1, 2))]


def stream_bound(poly):
    c0, c1, c = poly
    def f(n):
        return c0 + c1 * n + c * n**2
    ensure(0 < f(1) < f(2) < 10, "prefix hypothesis")
    # The first difference at input 1 is positive, hence the shift is 2.
    prefix, factor = (10*f(1) + f(2))/100, Q(1, 100)
    p = max(prefix.numerator, prefix.denominator, factor.numerator, factor.denominator)
    shifted = [f(2), c1 + 4*c, c]
    threshold = sum(map(abs, shifted[:2])) / c + 1
    calendar = ceil(2*threshold + (1 + 1/c)*2*b)
    growth = ceil(sum(map(abs, shifted))) + 1
    digit_bound = ceil(1 + 1/c + threshold + 2)**2
    return max(3, p, calendar, 2*(3*(4*growth*digit_bound*2)))


def power(i, k):
    return 4 * Q(b)**k / polys[i][2]


def radius(L):
    T = (D+1)*L + 20
    return next(R for R in count() if all(power(i, -R) <= Q(1, T*T)
                and power(i, R) > T*T for i in range(r)))


def grid(i, k, N):
    x = power(i, k) * N*N
    return Q(isqrt(x.numerator // x.denominator), N)


def approx(i, k, L):
    N = (L+1)*(abs(k)+1)
    w = grid(i, k, N)
    return w, (k*w - (w + grid(i, k+1, N))/(b-1))/2


def certificate(L):
    R = radius(L)
    abc = list(product(range(r), range(-R, R+1)))
    values = {x: approx(*x, L) for x in abc}
    keys = {x: power(*x) for x in abc}
    gap = Q(30+2*D, L)
    witnesses = {}
    words = []
    for n in range(D+1):
        for u in product(abc, repeat=n):
            words.append((u, tuple(sorted(keys[x] for x in u)),
                          sum((values[x][0] for x in u), Q(0)),
                          sum((values[x][1] for x in u), Q(0))))
        for t in product(range(r), repeat=n):
            for anchor, key, w, _ in words:
                if tuple(i for i, _ in anchor) != t or w+D+20 > L:
                    continue
                if any(vk != key and abs(vw-w) < gap for _, vk, vw, _ in words):
                    continue
                group = [(v, m) for v, vk, _, m in words if vk == key]
                if any(sorted(v) != sorted(u) and abs(vm-um) < gap
                       for (v, vm), (u, um) in product(group, repeat=2)):
                    continue
                witnesses[t] = tuple(k for _, k in anchor)
                break
            else:
                return None
    return R, len(words), witnesses


def bounds(B, L, R, J):
    A = D*B*(B+R+1)
    C = (2*(B+1))**D
    W = B*(R+2*B**2)*B**R
    N = B+R+2+2*(D+1)*L*(W+B*(B+R+1))
    F = max(16, L*(1+B+2*D+4*B*D+4*B*r*D))
    start = max(N, F, N+4+J**2+L*(8*A+(J*C**2)**2))
    q = J**2+1
    n = max(1, start)+q
    def transfer(p):
        s = (1+B*B+B)*D
        return s + ((D+1)*B+1+s)*p
    E = max(n+transfer(b*L*n).bit_length(),
            q+transfer((b+1)*L*L*(q+1)).bit_length())
    return start, E


if __name__ == "__main__":
    sizes = [stream_bound(p) for p in polys]
    B = max(b, r, (D+1)**r, *sizes, *(ceil(1/p[2]) for p in polys))
    print("stream bounds", sizes)
    for j in count():
        L = 10**j
        result = certificate(L)
        if result is not None:
            break
    R, J, witnesses = result
    for word, offsets in witnesses.items():
        print("word", word, "offsets", offsets)
    start, E = bounds(B, L, R, J)
    print("B, L, R, J", B, L, R, J)
    print("start =", start)
    print("K =", b, "^", E)
    record = Path(__file__).with_name("audit") / "examples.log"
    if record.exists():
        observed = record.read_text()
        ensure(f" B := {B}, L := {L}, R := {R}, J := {J} " in observed, "code mismatch")
        ensure(f"start = {start}\nK = {b} ^ {E}\n" in observed, "bound mismatch")
        print("PASS comparison with Lean output")
