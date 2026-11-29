# MO 461264: two partitions with a common pair

Source: https://mathoverflow.net/questions/461264 (no answer on MathOverflow as of 2026-11-29).

## The question

`U` has `n` elements, and `P₁ ≠ P₂` are two partitions of `U` into `k` blocks. When must there be
`x ≠ y` lying in a common block of `P₁` and in a common block of `P₂`? In particular, is this still forced
when `k ≥ √n`?

## Answer: exactly when `k² < n` (for `2 ≤ k < n`)

- **If `k² < n`, it is forced.** Send each point to the pair (its block in `P₁`, its block in `P₂`).
  There are only `k²` pairs, so two points get the same pair (pigeonhole).
- **If `n ≤ k²`, it can be avoided.** Write each point as `i = qk + r` with `0 ≤ r < k`; then `q < k`.
  Label `c₁(i) = r` and `c₂(i) = (r + q) mod k`.
  - Both labellings are onto: the points `0, …, k−1` already take every value.
  - They give different partitions: `0` and `k` share a block of `P₁` but not of `P₂` (this uses `k ≥ 2`).
  - The pair `(c₁(i), c₂(i))` determines `r`, then `q`, hence `i`. So no two points share a block in both
    partitions.

So the answer to "is it still true for `k ≥ √n`?" is no, as soon as `k² ≥ n`. For `k = 1` or `k = n` there
is only one partition into `k` blocks, so the question is empty there.

A comment under the question already sketched the `√n` threshold. The exact statement and the machine-checked
proof are new here.

## Files

- `statement.lean`: `main : ∀ n k, 2 ≤ k → k < n → (Forced n k ↔ k ^ 2 < n)`.
- `proof.lean`: the Lean 4 / Mathlib proof (axioms: `propext`, `Classical.choice`, `Quot.sound`).

Proved and formalized by Claude (Opus 5.5), with @antonumias24-tech.
