# OEIS A319528: σ(7n) = 8σ(n) iff 7 ∤ n

**Statement (Lean target `OMA.S_oeis_a319528.main`).** For every integer `n ≥ 1`,
`σ(7n) = 8·σ(n)` if and only if `7` does not divide `n`, where `σ` is the sum of divisors.
Status: known result (a comment on the OEIS entry), formalized here for the first time.

## The mathematics

The proof works for any prime `p` in place of 7: `σ(pn) = (p+1)σ(n) ⟺ p ∤ n`.

1. Write `n = p^e · m` with `p ∤ m` (factor out the full power of `p`).
2. `σ` is multiplicative and `p^k` is coprime to `m`, so
   `σ(pn) = σ(p^{e+1}) σ(m)` and `(p+1)σ(n) = (p+1) σ(p^e) σ(m)`.
3. Put `S_e = σ(p^e) = 1 + p + … + p^e`. Then `S_{e+1} = 1 + p·S_e`, while `(p+1)S_e = S_e + p·S_e`.
   Since `σ(m) > 0`, the two sides are equal iff `S_e = 1`, i.e. iff `e = 0`, i.e. iff `p ∤ n`.

## The Lean proof

- `geom`: `∑_{k<e+2} p^k = 1 + p · ∑_{k<e+1} p^k` (shift the sum, `Finset.sum_range_succ'`).
- `key`: the general statement for a prime `p`, using `Nat.exists_eq_pow_mul_and_not_dvd`,
  `ArithmeticFunction.isMultiplicative_sigma`, `sigma_one_apply_prime_pow` and cancellation by `σ(m) > 0`.
- The target is `key 7`, with `7 + 1` normalised to `8` by `simpa`.

Written by Claude (claude-opus-5-5) in one pass; it compiled on the second try (the first failed only
because a light import lacked the `norm_num` extension for primality).
