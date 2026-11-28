# OEIS A025272: Mathar's recurrence for a convolution sequence

**Statement (Lean target `OMA.S_oeis_a025272.main`).** Let `a : ℕ → ℚ` satisfy
`a(1) = a(2) = a(3) = 1`, `a(4) = 2` and `a(n) = Σ_{k=1}^{n-1} a(k)·a(n-k)` for `n ≥ 5`. Then for every `n ≥ 6`

`n·a(n) + (n+1)·a(n-1) + (50-20n)·a(n-2) + (4n-18)·a(n-3) + (24n-134)·a(n-4) + (20n-140)·a(n-5) = 0`.

Status: known result. R. J. Mathar conjectured this recurrence on the OEIS entry (Nov 2014). The entry
also records V. Kotesovec's recurrence `n·a(n) = 2(2n-3)·a(n-1) - 2(2n-9)·a(n-3) - 4(n-6)·a(n-4)`, and
Mathar's recurrence is Kotesovec's at `n` plus 5 times Kotesovec's at `n-1`. The formalization here
proves both.

## The mathematics

1. Let `A(x) = Σ_{n≥1} a(n) xⁿ`. The convolution recurrence gives `A² = A - x + x³ + x⁴`
   (the coefficients of `x²`, `x³`, `x⁴` are fixed by the initial values).
2. Put `B = 1 - 2A`, so `b(0) = 1` and `b(n) = -2a(n)` for `n ≥ 1`. Then
   `B² = 1 - 4A + 4A² = Q`, where `Q = 1 - 4x + 4x³ + 4x⁴` is a polynomial.
3. Differentiate: `2 B B' = Q'`. Multiply by `B`: `2 Q B' = 2 B² B' = B Q'`, with
   `Q' = -4 + 12x² + 16x³`.
4. Compare the coefficients of `x^m` (with `m ≥ 4`) on both sides of `2 Q B' = B Q'`:
   `2[(m+1)b(m+1) - 4m·b(m) + 4(m-2)b(m-2) + 4(m-3)b(m-3)] = -4b(m) + 12b(m-2) + 16b(m-3)`.
   Substituting `b = -2a` (all indices are at least 1) and `n = m+1` gives Kotesovec's recurrence
   for every `n ≥ 5`.
5. Mathar's recurrence at `n ≥ 6` is Kotesovec's at `n` plus 5 times Kotesovec's at `n-1`
   (a linear identity between the coefficients).

## The Lean proof

- `b a`: the coefficients of `B = 1 - 2A`, with `b_pos : 1 ≤ k → b a k = -2 * a k`.
- `sum_range_split`: splits `Σ_{k<n+1} f k` into `f 0 + Σ_{k ∈ [1, n-1]} f k + f n`
  (`Finset.sum_range_succ`, `Finset.sum_range_eq_add_Ico`).
- `sq_eq`: `(mk (b a))^2 = 1 - C 4 * X + C 4 * X^3 + C 4 * X^4`, coefficientwise via `coeff_mul` and
  `Finset.Nat.sum_antidiagonal_eq_sum_range_succ`; the cases `n ≤ 4` are computed, for `n ≥ 5` the
  middle of the sum is `4 a(n)` by the hypothesis.
- `key`: from `B^2 = Q`, `2 * Q * B' = B * Q'` using Mathlib's formal derivative
  `PowerSeries.derivative` (`d⁄dX`) and `derivative_pow`.
- `dQ`: the derivative of `Q`, coefficientwise with `coeff_derivative`.
- `kotesovec`: the coefficient of `x^(j+4)` in `key`, extracted with `coeff_X_pow_mul'` and
  `coeff_C_mul`, then `linear_combination`.
- `OMA.solution`: `n = j + 6`, `linear_combination k1 + 5 * k0` with Kotesovec at `j+6` and `j+5`.

Written by Claude (claude-opus-5-5). The derivative route (the classical proof that an algebraic
generating function is D-finite) went through on the second compile; the first attempt only lacked the
`interval_cases` import and had two redundant rewrites.
