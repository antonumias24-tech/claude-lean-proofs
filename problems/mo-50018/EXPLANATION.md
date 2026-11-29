# MO 50018: a question on cosets

Source: https://mathoverflow.net/questions/50018 (asked in 2010; no answer on MathOverflow as of 2026-11-29).

## The question

Let `G₁, G₂, G₃` be subgroups of finite index of a group `G`, and let `x₁, x₂, x₃ ∈ G`. Suppose the right
cosets `A = G₁x₁`, `B = G₂x₂`, `C = G₃x₃` are pairwise disjoint and satisfy
- `G₁(B ∪ C) = B ∪ C`,
- `G₂(A ∪ C) = A ∪ C`,
- `G₃(A ∪ B) = A ∪ B`.

Must two of the indices be equal?

## Answer: yes

Suppose the three indices are distinct, and rename the subgroups so that `[G:H] < [G:K] < [G:L]`, with
cosets `Hx`, `Ky`, `Lz`. Let `N` be the normal core of `H ∩ K ∩ L`. It is normal of finite index, so
`G/N` is finite. In `G/N`, a coset of a subgroup `S ⊇ N` has `|G/N| / [G:S]` elements. Write `c_S` for
this number; then `c_L < c_K < c_H`.

1. **`K ≤ H`.** Since `H(Ky ∪ Lz) = Ky ∪ Lz`, the coset `Hg` is contained in `Ky ∪ Lz` for every
   `g ∈ Ky ∪ Lz`.
   - If some `k ∈ K` were not in `H`, then `Hy` and `Hky` would be two disjoint `H`-cosets inside
     `Ky ∪ Lz`.
   - Counting in `G/N` would then give `2c_H ≤ c_K + c_L`, which is impossible since `c_K, c_L < c_H`.
2. **A contradiction.** Since `K(Hx ∪ Lz) = Hx ∪ Lz`, the coset `Kz` lies in `Hx ∪ Lz`.
   - `Kz` cannot lie inside `Lz`, because `c_K > c_L`. So some `kz` lies in `Hx`.
   - Since `k ∈ K ≤ H`, this gives `z ∈ Hx`, contradicting `Hx ∩ Lz = ∅`.

Only the first two conditions are needed, applied to the subgroups of smallest and middle index.

## Lean

- `statement.lean` is the faithful statement. Cosets are written `(Gᵢ : Set G) * {xᵢ}`, with pointwise
  products of sets.
- `proof.lean` contains `OMA.solution`. It depends only on `propext`, `Classical.choice` and `Quot.sound`.
  - **`key`** proves the ordered case. It counts images in `G ⧸ N` using
    `Subgroup.index_map_eq` and `Subgroup.card_mul_index`.
  - **The main theorem** handles the six orderings of the indices.
- No small counterexample exists either: a brute-force search found none in the abelian groups of order
  up to 48, nor in `S₃` and `S₄`. This is consistent with the theorem.

Found and formalized by Claude (Opus 5.5), with @antonumias24-tech.
