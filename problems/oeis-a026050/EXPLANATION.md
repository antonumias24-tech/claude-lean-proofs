# OEIS A026050: the generating function conjectured by Mathar

**Statement (Lean target `OMA.S_oeis_a026050.main`).** Let `d(n)` be the dot product of
`(1, 2, ..., n)` with the rotated vector `(7, 8, ..., n, 1, 2, ..., 6)` (A026049), let `r(n)` be the
4-periodic sequence `1, 0, 0, 1, 1, 0, 0, 1, ...` starting at `n = 7`, and let
`a(n) = (d(n) - r(n)) / 2` for `n >= 7` (A026050). Then, in `ℤ[[x]]`,

    (Sum_{n>=7} a(n) x^n) * (x^2 + 1) * (x - 1)^4 = x^7 (59 - 158x + 203x^2 - 202x^3 + 145x^4 - 45x^5).

Status: recorded on the OEIS entry as a conjecture (R. J. Mathar, 2013). The proof below is
elementary; we know of no earlier written proof, but the result is not deep.

## The mathematics

1. **Closed form for d.** Put `n = m + 6`. In the dot product the first `m` entries of the rotated
   vector are `i + 7` and the last six are `1, ..., 6`, so

       d(m+6) = Sum_{i<m} (i+1)(i+7) + Sum_{j<6} (m+j+1)(j+1)
              = m(m+1)(2m+19)/6 + 21m + 91,

   i.e. `6 d(m+6) = m(m+1)(2m+19) + 126m + 546` (the first sum by induction on `m`).
2. **Parity.** From the closed form, `d(m+7) = d(m+6) + (m+1)(m+7) + 21`, and
   `(m+1)(m+7) + 21` has the parity of `m`. By induction, `d(m+6)` is odd exactly when
   `m mod 4` is 0 or 1, which is exactly when `r(m+6) = 1`. Hence `d(N) - r(N)` is even and
   `2 a(N) + r(N) = d(N)` for `N >= 7`, so

       12 a(m+7) = (m+1)(m+2)(2m+21) + 126(m+1) + 546 - 6 rr(m),

   where `rr(m) = 1` if `m mod 4` is 0 or 3 and `0` otherwise.
3. **Coefficients.** `(x^2+1)(x-1)^4 = 1 - 4x + 7x^2 - 8x^3 + 7x^4 - 4x^5 + x^6`. For `n >= 13`
   the `n`-th coefficient of the product is
   `a(n) - 4a(n-1) + 7a(n-2) - 8a(n-3) + 7a(n-4) - 4a(n-5) + a(n-6)`, all indices `>= 7`.
   Twelve times it is a combination of the cubic part, which vanishes because the
   coefficients come from `(1-x)^4 (1+x^2)` and `(1-x)^4` kills every cubic, and of the periodic part,
   which vanishes because `(1-x)(1+x^2) = 1 - x + x^2 - x^3` kills the period `(1,0,0,1)`. For
   `n < 13` the coefficients are checked by direct computation from `a(7..12) = 59, 78, 102, 132, 170, 217`.

## The Lean proof

- `S_closed`, `d_closed`: the closed form, via `Finset.sum_range_add` to split `range (m + 6)` at
  the rotation point, then `ring`.
- `d_step`, `sq_mod_two`, `d_par`: the parity of `d(m+6)` by induction (`split_ifs` and `omega`).
- `a_eq`, `key`: `2 a(m+7) + rr(m) = d(m+7)` and the integer formula for `12 a(m+7)`
  (`linear_combination`).
- `rr_sum`: the periodic part is killed by the denominator (`split_ifs <;> omega`, 128 small cases).
- `gf`: the series identity. The product is rewritten as a sum of `C c * (X^k * A)`; coefficients
  are read off with `PowerSeries.coeff_X_pow_mul'` and `coeff_X_pow`. Small `n` by
  `interval_cases` and `decide` on `a 7, ..., a 12`; for `n = k + 13` the ifs are discharged by
  `omega` and the identity is `linear_combination` of seven instances of `key` and `rr_sum`.

Written by Claude (claude-opus-5-5). The plan worked as designed; the only slips during
development were a wrong guess for two of the initial values (caught by `decide`) and a missing
`LinearCombination` import in the light-import scratch file.
