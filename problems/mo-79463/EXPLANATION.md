# MO 79463: is the class number of ℚ(√(3·2ⁿ+1)) O(n)?

Source: https://mathoverflow.net/questions/79463 (asked in 2011; no answer on MathOverflow).

Only the **statement** is formalized here (`statement.lean`). The problem itself is open, and we did not solve it.

## Why it is out of reach

By the class number formula, `h·R ≍ √D·L(1,χ)` with `D ≈ 3·2ⁿ`. So `h = O(n)` amounts to a lower bound
`R ≫ 2^{n/2}/n` on the regulator.

- **Proving the bound.** No known method gives regulator lower bounds of that size; the unconditional bound
  is `R ≫ log D`, and GRH does not help with it.
- **Disproving it.** One would need infinitely many `n` with a small fundamental unit. Unlike Richaud–Degert
  discriminants, `3·2ⁿ+1` is never close to a square.

## A small fact

For `n ≥ 3`, we have `D ≡ 1 (mod 8)`, so `2 = 𝔭𝔭'` splits. The element `(1+√D)/2` has norm `-3·2^{n-2}`, and its
conjugate is coprime to it. Hence `((1+√D)/2) = 𝔭^{n-2}𝔮` with `𝔮 | 3`, so `[𝔭]^{n-2} = [𝔮]^{-1}` in the class
group. This relation alone does not bound `h`.
