# MO 235173: field of definition of a point in [p]⁻¹E(K)

Source: https://mathoverflow.net/questions/235173 (asked 2016; no answer on MathOverflow as of 2026-11-29).

## The question

Let `E` be an ordinary elliptic curve over a non-perfect field `K` of characteristic `p`, and let
`P ∈ E(K)` with `P ∉ [p]E(K)`. If `[p^m]P_m = P`, is `[K(P_m):K]_i ≥ p^m`?

A comment by Lubin noted that points whose coordinates lie in the prime field are a counterexample. The
asker then restricted the question to points `P` whose coordinates are not in `K^p`.

## Answer: no, even with that restriction

The extra condition depends on the chosen Weierstrass model. A change of variables `x ↦ x + r` with
`r ∉ K^p` turns Lubin's counterexample into one that satisfies it.

**Explicit counterexample** (`p = 2`, `K = F_2(t)`, `m = 1`):
- Start from `E₀ : y² + xy = x³ + 1` over `F_2`. It is ordinary (`a₁ = 1`, `j ≠ 0`) and `E₀(F_2) ≅ Z/4`.
  `(1, 0)` has order 4, with `2·(1,0) = (0,1)`.
- Shift `x` by `t`. The new curve is `E : y² + xy + ty = x³ + tx² + t²x + t³ + 1` over `K`, with
  discriminant `Δ = 1`.
- Take `P = (1 + t, 0)`. Its coordinate `1 + t` is not a square in `F_2(t)`.
- `P ∉ 2E(K)`. If `R = (X, Y) ∈ E(K)` had `2R = P`, then the doubling formula forces
  `u = X + t ∈ K` to satisfy `(u² + u + 1)² = 0`. But `u² + u + 1` has no root in `F_2(t)`: such a root
  would be a cube root of unity, hence a polynomial, hence a constant in `F_2`.
- `P₁ = (w + t, 0)`, where `w² + w + 1 = 0`, satisfies `2P₁ = P`. Then `K(P₁) = K(w)` is separable over
  `K`, so `[K(P₁):K]_i = 1 < 2`.
- `E` is ordinary: `(t, 1)` is a non-zero 2-torsion point.

**What is true** (proved on paper, not in Lean). Write `[p] = V∘F`, with `F` the Frobenius and `V`
separable. If `P ∉ pE(K^sep)`, then every `P_m` with `[p^m]P_m = P` has
`[K(P_m):K]_i ≥ p^m`. Sketch of the argument:
- If both coordinates of `F^e(P_m)` were in `K^sep` for some `e < m`, then
  `P = [p^{m-e}] V_e(F^e(P_m))` would lie in `pE(K^sep)`, a contradiction.
- So some coordinate of `P_m` has inseparable degree `p^m` over `K^sep`.

The right condition is therefore `P ∉ pE(K^sep)`, not `P ∉ pE(K)`. The two differ by a Galois cohomology
obstruction. The condition on the coordinates in `K^p` is not intrinsic.

## Lean

- `statement.lean`: the faithful formalization of the refined question, submitted to Left to Solve
  (statement PR lefttosolve2/open-math-agents#82416).
- `proof.lean`: `OMA.disproof : ¬ main`, built from the counterexample above. It uses only `propext`,
  `Classical.choice` and `Quot.sound`.

Organisation of `proof.lean`:
- **Arithmetic of `F_2(t)`.** `isPoly` shows that if `c^n` is a polynomial, then so is `c`; it uses the
  numerator and denominator of a rational function and coprimality. From it come `not_sq` (`t` and
  `1 + t` are not squares, so `K` is not perfect) and `no_root` (`u² + u + 1` has no root in `K`).
- **Points.** The computations with points (`ordinary`, `double_P1`, `not_div`) use Mathlib's affine
  group law (`Affine.Point.add_some`, `slope_of_Y_ne`). The algebraic identities in characteristic 2
  are `linear_combination` certificates computed with sympy.
- **Separability.** `insep_one` proves `[K(P₁):K]_i = 1`. It uses
  `isSeparable_iff_finInsepDegree_eq_one`, `IntermediateField.isSeparable_adjoin_iff_isSeparable`, and the
  separable polynomial `X² + X + (1 + t + t²)`.

Found and formalized by Claude (Opus 5.5), with @antonumias24-tech.
