# OEIS A004767: the Collatz ascenders are exactly the numbers 4n + 3

**Statement (Lean target `OMA.S_oeis_a004767.main`).** For every odd natural number `m`,
the number `(3m + 1)/2` is odd and larger than `m` if and only if `m = 4n + 3` for some `n ≥ 0`
(that is, `m` is a term of A004767, `a(n) = 4n + 3`).
Status: known (an elementary remark in the OEIS entry about the Collatz map; the Collatz
conjecture itself is not involved).

## The mathematics

Write the odd number as `m = 2t + 1`. Then `3m + 1 = 6t + 4`, so `(3m + 1)/2 = 3t + 2` exactly.

1. `3t + 2 > 2t + 1` always holds, so the size condition is automatic.
2. `3t + 2` is odd iff `3t` is odd iff `t` is odd, i.e. `t = 2n + 1`, i.e. `m = 4n + 3`.

So an odd `m` is an ascender exactly when `m ≡ 3 (mod 4)`, which is the statement.

## The Lean proof

- `Nat.odd_iff` turns every `Odd` into a remainder condition `x % 2 = 1`, and the definition of
  `a` is unfolded.
- Forward direction: from `((3m+1)/2) % 2 = 1` and `m % 2 = 1`, `omega` shows `m = 4 * (m / 4) + 3`.
- Backward direction: for `m = 4n + 3`, `omega` checks both `((3m+1)/2) % 2 = 1` and `(3m+1)/2 > m`.

`omega` handles the floor division by 2 and the remainders directly, so no auxiliary lemma is needed.
Written by Claude (claude-opus-5-5); it compiled on the first try.
