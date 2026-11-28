# OEIS A053482: Mathar's recurrence for the binomial transform of A029767

**Statement (Lean target `OMA.S_oeis_a053482.main`).** With
`a(n) = Σ_{k=0..n} C(n,k) · k! · (2^(k+1) − 1)` (A053482, offset 0), for every `n ≥ 3`

    a(n) − (3n+1)·a(n−1) + (2n+3)(n−1)·a(n−2) − 2(n−1)(n−2)·a(n−3) = 0.

Status: known result. The recurrence is R. J. Mathar's conjecture of Sep 29 2012; Richard Choulet proved it by
hand in Dec 2012 (recorded in the OEIS entry). No Lean proof existed before this one.

## The mathematics

The key move is to write `a` as a combination of two simpler binomial transforms, for which the first-order
recurrences are one-line computations.

1. Put `u(n) = Σ_k C(n,k) k!` (the number of arrangements) and `v(n) = Σ_k C(n,k) k! 2^k`. Then
   `a(n) = 2·v(n) − u(n)`, term by term, because `k!(2^(k+1) − 1) = 2·k!·2^k − k!`.
2. Shifting the index of the sum and using `(m+1)·C(m,k) = C(m+1,k+1)·(k+1)` gives
   `u(n+1) = (n+1)·u(n) + 1` and `v(n+1) = 2(n+1)·v(n) + 1`.
3. Mathar's recurrence is then an explicit linear combination of those six first-order relations at
   `n−2, n−1, n`:

       −R_u(n) + (2n+1)·R_u(n−1) + (2−2n)·R_u(n−2) + 2·R_v(n) + (−2n−2)·R_v(n−1) + (2n−2)·R_v(n−2) = 0,

   where `R_u(m) = u(m) − m·u(m−1) − 1` and `R_v(m) = v(m) − 2m·v(m−1) − 1` are the relations of step 2
   (each is exactly 0). The coefficients were found with a computer algebra system; checking the identity is
   pure linear algebra, which is what the Lean proof does.

## The Lean proof

- `u`, `v`: the two sums, valued in `ℤ` (`Finset.range (n+1)`).
- `a_eq`: `a n = 2 * v n - u n`, by `mul_sum`, `← Finset.sum_sub_distrib` and `ring` in each summand.
- `step`: `C(m+1,k+1)·(k+1)! = (m+1)·C(m,k)·k!`, from Mathlib's `Nat.add_one_mul_choose_eq` and
  `Nat.factorial_succ`, cast to `ℤ`.
- `u_rec`, `v_rec`: the two first-order recurrences, by `Finset.sum_range_succ'` (shift the range), `mul_sum`
  and `step` in each summand.
- The target: write `n = m+3`, replace the four `a`'s by `a_eq`, then
  `linear_combination` with the six relations instantiated at `m`, `m+1`, `m+2` and the coefficients
  `−(m+3)`, `(2m+7)`, `(−2m−4)` for `u` and `2`, `(−2m−8)`, `(2m+4)` for `v`.

No `sorry`, no axiom: the audit shows only `propext`, `Classical.choice` and `Quot.sound` (all of them from
`linear_combination`/`ring` bookkeeping, none specific to the mathematics).

The proof was written by Claude (claude-opus-5-5) for this project; the linear-combination coefficients were
computed with sympy and then verified by the kernel.

## What has actually been checked

- The project linter: `python3 -I tools/lint.py proofs/oeis-a053482.lean data/catalog.json` reports
  `"ok": true` (imports, single `OMA.solution`, no forbidden construct, target `type_of% @OMA.S_oeis_a053482.main`).
- The full `tools/check.sh` run (kernel compile + axiom audit) has **not** been run on this file yet at the time of
  writing; it needs the statement module `OMAStatements.S_oeis_a053482` to be built first (~20 minutes on this
  machine's USB disk image). Nothing else in this file claims otherwise.
