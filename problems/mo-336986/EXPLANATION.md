# MO 336986: the contour integral behind a sum of exponentials

Source: https://mathoverflow.net/questions/336986 (asked in 2019; no answer on MathOverflow as of 2026-11-29).

## The question

With `j² = -1` and positive reals `a_1, …, a_n`, a paper defines

```
pdf(I) = e^I ∏ᵢ (-j aᵢ) ∫ dk/(2π) e^{jk(e^I - 1)} / ∏ᵢ (k - j aᵢ)
```

and states that, when the `aᵢ` are pairwise distinct,

```
pdf(I) = (∏ᵢ aᵢ) ∑ᵢ f(aᵢ, I) / (aᵢ ∏_{m≠i} (a_m - aᵢ)),   f(a, I) = a exp(I - a(e^I - 1)).
```

The asker wanted to know how to derive the second formula from the first.

## Answer: the formula holds for `n ≥ 2` and `I > 0`, and is proved in Lean

Write `x = e^I - 1 > 0` and `Cᵢ = ∏ⱼ aⱼ / ∏_{m≠i} (a_m - aᵢ)`.

1. **The function behind the integral.** Let `g(t) = ∑ᵢ Cᵢ e^{-aᵢ t}` for `t > 0` and `g(t) = 0` otherwise.
   Each term is integrable, and `∫_0^∞ e^{-2πitw} e^{-aᵢ t} dt = 1/(aᵢ + 2πiw)`, so the Fourier transform is
   `𝓕g(w) = ∑ᵢ Cᵢ / (aᵢ + 2πiw)`.
2. **Partial fractions.** The Lagrange basis polynomials at the nodes `-aᵢ` sum to `1`. Evaluated at
   `s = 2πiw`, this gives `∑ᵢ Cᵢ / (aᵢ + s) = ∏ⱼ aⱼ / ∏ⱼ (aⱼ + s)`.
3. **Integrability.** Since `|aⱼ + 2πiw| ≥ min(aⱼ, 1)·√(1 + w²)`, for `n ≥ 2` the transform is bounded by
   a constant times `1/(1 + w²)`, so it is integrable.
4. **Fourier inversion** at the continuity point `x > 0` gives `∫ e^{2πiwx} 𝓕g(w) dw = g(x)`.
5. **Back to the paper's integral.** The substitution `k = 2πw` and the identity
   `(-j a)/(k - j a) = a/(a + jk)` turn the paper's expression into exactly this inverse transform.
   Hence `pdf(I) = e^I g(x) = e^I ∑ᵢ Cᵢ e^{-aᵢ x}`, which is formula (2).

This is the residue computation (closing the contour in the upper half plane, the poles at `k = j aᵢ`),
done without a residue theorem.

## Why the hypotheses

- For `n = 1` the integrand decays only like `1/k`. It is then not absolutely integrable, and the
  formula holds only as an improper integral.
- For `I < 0` the integral is `0`. `I = 0` is the jump point of the density.
- The formula divides by `aᵢ` and by `a_m - aᵢ`. The paper treats zero or repeated `aᵢ` as limits.

## Files

- `statement.lean`: the statement as submitted to Left to Solve.
- `proof.lean`: the Lean 4 / Mathlib proof (axioms: `propext`, `Classical.choice`, `Quot.sound`).

Proved and formalized by Claude (Opus 5.5), with @antonumias24-tech.
