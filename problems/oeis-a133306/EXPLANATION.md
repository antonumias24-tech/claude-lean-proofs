# OEIS A133306: Mathar's recurrence for a Narayana-type sum (p = 5, q = 6)

**Statement (Lean target `OMA.S_oeis_a133306.main`).** With `a(0) = 1` and, for `n ≥ 1`,

    a(n) = (1/n) · Σ_{i=0..n−1} C(n,i) · C(n,i+1) · 5^i · 6^(n−i),

for every `n ≥ 2`

    (n+1)·a(n) + 11·(−2n+1)·a(n−1) + (n−2)·a(n−2) = 0.

Status: recorded in the OEIS entry as a conjecture (R. J. Mathar); open in the sense that no proof is noted there
and no Lean proof existed.

## The mathematics

Write `p = 5`, `q = 6`, `s = p+q = 11`, `t = pq = 30` and `P(x) = (1+px)(1+qx) = 1 + s·x + t·x²`. Expanding
`(1+px)^n (1+qx)^n` one finds

    n·a(n) = q · [x^(n−1)] P(x)^n,

which turns the sequence into a family of coefficients of powers of a quadratic.

Two applications of the Euler identity `[x^k] (x·f′ − k·f) = 0` to powers of `P` give

1. a recurrence for the *central* coefficients `b(m) = [x^m] P^m`:
   `(m+2)·b(m+2) = s·(2m+3)·b(m+1) − (m+1)·b(m)`;
2. a relation between *neighbouring* coefficients: `[x^(m+2)] P^(m+1) = t·[x^m] P^(m+1)`.

Together with the expansion `b(m+2) = [x^(m+2)]P^(m+1) + s·[x^(m+1)]P^(m+1) + t·[x^m]P^(m+1)` they link `b` to
`a`: `b(m+2) − s·b(m+1) = 2p·(m+1)·a(m+1)`. Eliminating the central and neighbouring coefficients between those
relations at `m`, `m+1`, `m+2` produces the required recurrence. The point of the numbers `(p,q) = (5,6)` is that

    s² − 4t = (q − p)² = 1,

which is exactly why the coefficient of `a(n−2)` in the recurrence is `1` (and `(n−2)` after clearing `m`).

## The Lean proof

`P`, `J u = 1 + u·X`, the coefficient formula `j_coeff : [x^k] (J u)^n = u^k · C(n,k)`, then

- `a_coeff`: `n·a(n) = q·[x^(n−1)] P^n`, by expanding the product and matching indices
  (`Finset.Nat.sum_antidiagonal_eq_sum_range_succ`);
- `euler_zero`: `[x^k] (X·f′ − k·f) = 0` (`Polynomial.derivative`, `coeff_X_mul`);
- `central_rec` and `neighbor_coeff`: the two identities above, as applications of `euler_zero` to `H·P^(m+1)`
  with `H = t·X² − 1` and to `P^(m+2)`;
- `related`: `b(m+2) − s·b(m+1) = 2p·(m+1)·a(m+1)`;
- `recur`: the recurrence in the shifted variable `m`, obtained by `linear_combination` of `central_rec (m+1)`,
  `central_rec (m+2)`, `related m`, `related (m+1)`, `related (m+2)` and a cancellation;
- the target itself: the case `n = 2` by `decide +kernel`, then `n = m+3` from `recur m`.

## Provenance and what has actually been checked

This proof is a **mechanical adaptation** — constants only, no change of structure or tactics — of the proof of
the twin problem A133307 (`(p,q) = (6,7)`, coefficient `13`), written by **@sserene7**. The substitution table
was computed and verified by **Claude**, the adaptation was carried out by **DeepSeek V4.1 Flash** under Claude's
direction, and the diff was checked line by line by Claude: the only changes are
`P : 1+13X+42X² ↦ 1+11X+30X²`, the factor `q = 7 ↦ 6`, the summands `6^i·7^(n−i) ↦ 5^i·6^(n−i)`, `s = 13 ↦ 11`,
`t = 42 ↦ 30`, `2p = 12 ↦ 10`, and the module name.

Checked so far: the project linter (`tools/lint.py`, `"ok": true`) and a compilation of the statement together
with the proof (statement's `main` renamed `main_stmt`, `import Mathlib` replaced by the four light imports
actually needed), which succeeds with no error. What is **not** done yet: the full `tools/check.sh` run on
`proofs/oeis-a133306.lean` (it needs the statement module `OMAStatements.S_oeis_a133306` to be built first, which
takes about 20 minutes on this machine's USB disk image).
