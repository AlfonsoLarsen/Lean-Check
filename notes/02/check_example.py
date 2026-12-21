"""Check the decimal in Section 1 with exact arithmetic (Python 3)."""
from fractions import Fraction

# For k >= 2, consecutive real powers of 3/2 differ by more than 1.
exponents = [3**k // 2**k for k in range(2, 11)]
assert exponents == [2, 3, 5, 7, 11, 17, 25, 38, 57]
lower = sum(Fraction(1, 2**u - 1) for u in exponents[:-1])
# The rest is bounded by 2 * sum_{m >= 57} 2^(-m).
error = Fraction(4, 2**exponents[-1])
upper = lower + error
places = 12
digits = int(lower * 10**places)
if digits != int(upper * 10**places) or digits != 516818735498:
    raise ArithmeticError("Decimal enclosure failed")
print("Exponents through k = 9", exponents[:-1])
print("First omitted exponent", exponents[-1])
print("Lower bound", lower)
print("Tail bound", error)
print("Upper bound", upper)
print(f"Certified decimal prefix 0.{digits:012d}...")
