# MO 162476: number cubes with consecutive line sums

Source: https://mathoverflow.net/questions/162476 (asked in 2014; no answer on MathOverflow as of 2026-11-29).

## The question

Place integers in an `n × n × n` array so that its `3n²` line sums are consecutive integers. The asker had
ad hoc solutions for `n = 2, 3, 5, 7` and a product construction, and asked for a general construction,
"say, for all primes".

## Answer: an explicit construction for every odd `n`

The construction works for every odd `n`. Together with `n = 2`, it covers every prime; with the asker's
product construction, it covers every `n ≥ 2`.

Write `n = 2k + 1`.

**Ingredients.**
- Let `f : ℤ/n → [-k, k]` be the centred representative.
- Let `h_0, h_1, h_2 : ℤ/n → {-1, 0, 1}` be such that, for each `d`, `(h_0(d), h_1(d), h_2(d))` is a
  permutation of `(-1, 0, 1)`, and each `h_c` sums to `0`. Take the cyclic triple
  `(-1,0,1), (0,1,-1), (1,-1,0)` at `d = 0, 1, 2`, then alternate `(-1,0,1)` and `(1,0,-1)`.

**The three families.** Define
```
V_c(a, b) = 3 (n f(a+b) + f(a+2b)) + h_c(a+b)        (c = 0, 1, 2;  a, b ∈ ℤ/n)
```
1. **Zero sums.** For fixed `a` or fixed `b`, the maps `b ↦ a+b`, `b ↦ a+2b`, `a ↦ a+b` and `a ↦ a+2b` are
   bijections, because `n` is odd. So every row and every column of each `V_c` sums to `0`.
2. **Exactly the right values.** The map `(a,b) ↦ (a+b, a+2b)` is a bijection. Hence `t = n f(a+b) + f(a+2b)`
   takes each value of `[-(n²-1)/2, (n²-1)/2]` exactly once (a balanced base-`n` expansion). For each `t`,
   the three families take the values `3t-1, 3t, 3t+1`. So the `3n²` values `V_c(a,b)` are exactly the
   integers of `[-M, M]`, with `M = (3n²-1)/2`.
3. **The cube.** Put
   ```
   A(i,j,l) = [i=0]·V_0(j,l) + [j=0]·V_1(i,l) + [l=0]·V_2(i,j).
   ```
   Because the row and column sums vanish, the line in direction `d` through `(u,v)` sums to exactly
   `V_d(u,v)`. The `3n²` line sums are therefore the consecutive integers `-M, …, M`.

`check_construction.py` checks the construction numerically for odd `n` from 3 to 25.

## Lean

- `statement.lean`: `main : ∀ p, p.Prime → ∃ A : Fin p → Fin p → Fin p → ℤ, HasConsecutiveLineSums A`.
  Here "consecutive" means that the line-sum map is injective and its range is `[s, s + 3p²)`.
- `proof.lean`: `OMA.solution`, using only `propext`, `Classical.choice` and `Quot.sound`.
  - **Odd `p`.** The construction above is carried out over `ZMod (2k+1)`, and the inverse of 2 is
    `k + 1`.
  - **`p = 2`.** The asker's example, checked by `decide`.

A different statement for this question, formalizing only the `n = 2` example, was already pending
(lefttosolve2/open-math-agents#79751, by Genbox). The present statement formalizes the general question.

Found and formalized by Claude (Opus 5.5), with @antonumias24-tech.
