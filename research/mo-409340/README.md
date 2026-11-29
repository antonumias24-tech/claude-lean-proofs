# MO 409340 (Thomas's magic hourglass curve): bounded rational-point search

Statement (Left to Solve, merged): is there a rational `x` with `x ≠ 0, ±1` and a rational `y` with
`y² = P(x)`, where `P(x) = 49x¹² − 128x¹¹ − 298x¹⁰ + 320x⁹ + 1071x⁸ − 1856x⁷ + 1140x⁶ − 64x⁵ − 321x⁴ + 192x³ − 42x² + 1`?

## Result (negative, bounded)

- `P(0) = 1 = 1²`, `P(1) = 64 = 8²`, `P(−1) = 3136 = 56²`: these are the three known abscissae.
- `search.py` tests every reduced fraction `a/b` with `1 ≤ b ≤ 900` and `|a| ≤ 900` (about 985,000 values, exact
  rational arithmetic) and checks whether `P(a/b)` is the square of a rational (numerator and denominator both
  perfect squares in lowest terms).
- **No new point was found.** This is evidence only: it does not decide the question, and a point of large height
  would not be detected.

Nothing here is a proof. No claim of novelty is made; I did not search the literature for prior work on this curve.

Run: `python3 -I search.py 900` (about 25 s).
