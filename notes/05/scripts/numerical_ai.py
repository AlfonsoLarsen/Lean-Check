#!/usr/bin/env python3
"""Exact controls for AI.Realization at q = 1/2. Run with Python 3.

All arithmetic uses integers and fractions. The printed endpoints are
integer multiples of 10^(-PLACES), rounded outwards, including negatives.

Put N = u_K for the first omitted exponent. The sequence is strictly
increasing since consecutive real powers differ by at least 9/8.
For a_s(n) = n^s/(2^n-1), n >= N,
    a_s(n+1)/a_s(n) <= (1+1/N)^s/2 = rho_s < 1.
The omitted subseries is bounded by the full tail a_s(N)/(1-rho_s).

For x_k = 2^(-u_k) the omitted sum is at most e = 2^(1-N).
For any finite part of the tail, prod(1+x_k) <= 1/(1-e), since
prod(1-x_k) >= 1-sum x_k and 1+x_k <= 1/(1-x_k).
Writing P_k = prod_{i<k}(1+x_i), this bounds P_infty-P_K by
P_K*e/(1-e). It also bounds the error of the signed sum because
the absolute increments x_k P_k = P_{k+1}-P_k telescope.
These numerical enclosures check definitions, not independence.
"""

from fractions import Fraction as F

K = 12
PLACES = 48
SCALE = 10**PLACES


def u(k):
    return 3 ** (k + 2) // 2 ** (k + 2)


def fmt(integer):
    units, digits = divmod(abs(integer), SCALE)
    return ("-" if integer < 0 else "") + f"{units}.{digits:0{PLACES}d}"


def show(label, lo, hi):
    lower = (lo.numerator * SCALE) // lo.denominator
    upper = -((-hi.numerator * SCALE) // hi.denominator)
    assert F(lower, SCALE) <= lo <= hi <= F(upper, SCALE)
    assert upper - lower <= 1
    print(f"{label:7} [{fmt(lower)}, {fmt(upper)}]")


def main():
    N = u(K)
    print(f"q=1/2  u_k=floor((3/2)^(k+2))  K={K}  u_K={N}  places={PLACES}")
    print("width <= 10^(-%d) for each interval" % PLACES)
    moments = {}
    for s in (0, 1, 3, 5):
        partial = sum(F(u(k)**s, 2**u(k) - 1) for k in range(K))
        rho = F(N + 1, N)**s / 2
        assert 0 < rho < 1
        tail = F(N**s, 2**N - 1) / (1 - rho)
        moments[s] = (partial, partial + tail)
        show(f"M_{s}", *moments[s])
    for label, s, c in (("P_u", 1, -24), ("Q_u", 3, 240), ("R_u", 5, -504)):
        show(label, *sorted(1 + c*y for y in moments[s]))

    product, signed, unsigned = F(1), F(0), F(0)
    for k in range(K):
        increment = product * F(1, 2**u(k))
        signed += (-1)**k * increment
        unsigned += increment
        product *= 1 + F(1, 2**u(k))
    assert unsigned == product - 1
    e = F(1, 2**(N - 1))
    assert 0 < e < 1
    error = product * e / (1 - e)
    show("P_inf", product, product + error)
    show("T_alt", signed - error, signed + error)


if __name__ == "__main__":
    main()
