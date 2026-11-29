from fractions import Fraction
from math import gcd, isqrt
import sys
C = [1,0,-42,192,-321,-64,1140,-1856,1071,320,-298,-128,49]  # coeffs x^0..x^12
def poly(x):
    # x Fraction
    s = Fraction(0)
    for k, c in enumerate(C):
        s += c * x**k
    return s
def is_square(q):
    if q < 0: return None
    n, d = q.numerator, q.denominator
    rn, rd = isqrt(n), isqrt(d)
    if rn*rn == n and rd*rd == d:
        return Fraction(rn, rd)
    return None
B = int(sys.argv[1])
hits = []
seen = set()
for b in range(1, B+1):
    for a in range(-B, B+1):
        if gcd(a, b) != 1: continue
        x = Fraction(a, b)
        if x in seen or x in (0, 1, -1): continue
        seen.add(x)
        r = is_square(poly(x))
        if r is not None:
            hits.append((x, r))
            print("HIT x=", x, " y=", r, flush=True)
print("done, checked", len(seen), "hits", len(hits))
