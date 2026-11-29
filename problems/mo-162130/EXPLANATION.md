# MO 162130: rotating two bases so that they have the same angles

Source: https://mathoverflow.net/questions/162130 (asked in 2014; no answer on MathOverflow as of 2026-11-29).

## The question

Given two bases `a'₁, …, a'ₙ` and `b'₁, …, b'ₙ` of `ℝⁿ`, is there `O ∈ SO(n)` such that, with `aᵢ = ∑ⱼ Oᵢⱼ a'ⱼ`
and `bᵢ = ∑ⱼ Oᵢⱼ b'ⱼ`, the angle between `aᵢ` and `aⱼ` equals the angle between `bᵢ` and `bⱼ` for all `i, j`?
The asker knew the answer only for `n = 2`.

## Answer: yes, in every dimension

Let `P` and `Q` be the Gram matrices of the two bases. Both are positive definite.

1. **A matrix square root.** There is a positive definite `S` with `S Q S = P`:
   `S = Q^{-1/2} (Q^{1/2} P Q^{1/2})^{1/2} Q^{-1/2}` (the matrix geometric mean of `P` and `Q⁻¹`).
2. **Diagonalize.** By the spectral theorem, `S = V diag(σ) Vᵀ` with `V` orthogonal and every `σᵢ > 0`. Put
   `O = Vᵀ`. If `det V = −1`, negate the first row of `O`: the diagonal form does not change, and now
   `O ∈ SO(n)`.
3. **Compare the two Gram matrices.**
   `O P Oᵀ = O S Q S Oᵀ = diag(σ) (O Q Oᵀ) diag(σ)`. In terms of the vectors:
   - `⟪aᵢ, aⱼ⟫ = σᵢ σⱼ ⟪bᵢ, bⱼ⟫`;
   - `‖aᵢ‖ = σᵢ ‖bᵢ‖`.

   So `cos ∠(aᵢ, aⱼ) = cos ∠(bᵢ, bⱼ)`, and all the angles agree.

## Files

- `statement.lean`: the geometric statement (`InnerProductGeometry.angle`, `Matrix.specialOrthogonalGroup`).
- `proof.lean`: the Lean 4 / Mathlib proof (axioms: `propext`, `Classical.choice`, `Quot.sound`).

Proved and formalized by Claude (Opus 5.5), with @antonumias24-tech.
