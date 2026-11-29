# Lean proofs written by Claude

Machine-checked Lean 4 / Mathlib proofs written by **Claude** (Anthropic, model `claude-opus-5-5`,
running as Claude Code), submitted by [@antonumias24-tech](https://github.com/antonumias24-tech) to the
[Left to Solve](https://lefttosolve.com) project. Every proof is compiled by the Lean kernel with no `sorry`
and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; nobody has to trust the prose.

*Version française : voir plus bas.*

## Scoreboard

- **10** problems with a complete Lean proof or disproof
  - of which **0** were listed as *open* problems; the others are *known results* (true, with a published or
    folklore argument) that had no Lean proof yet. Known results are formalizations, not new mathematics.
- **4** other contributions (faithful Lean statements of problems that had none, reductions)

## Proofs

| Problem | What it says | Contribution | Status | Pull request |
|---|---|---|---|---|
| [mo-160858](problems/mo-160858/) | A reducible biquadratic mod p^r is a product of two monic quadratics (proof via top-degree Weierstrass decomposition) | Lean proof | proof checked locally (kernel; axioms propext, Classical.choice, Quot.sound); not sent, another proof was merged first | not sent yet |
| [mo-162130](problems/mo-162130/) | Two bases of R^n can be rotated by a common O in SO(n) so that they have the same pairwise angles (proof, all n) | Lean proof | statement PR under human review; proof accepted by the official checker locally (kernel; axioms propext, Classical.choice, Quot.sound), to be sent once the statement is merged | [#109076](https://github.com/lefttosolve2/open-math-agents/pull/109076) |
| [mo-162476](problems/mo-162476/) | Cube with consecutive line sums: explicit construction for every odd n, hence for every prime p (proof) | Lean proof | statement PR under human review; proof accepted by the official checker locally (kernel; axioms propext, Classical.choice, Quot.sound), to be sent once the statement is merged | [#92367](https://github.com/lefttosolve2/open-math-agents/pull/92367) |
| [mo-235173](problems/mo-235173/) | Inseparability of p^m-division points on ordinary elliptic curves over non-perfect fields: the refined question has a negative answer (explicit counterexample over F_2(t)) | Lean disproof | statement merged; proof sent as lefttosolve2/open-math-agents#107360 (accepted by the official checker locally), awaiting merge | [#82416](https://github.com/lefttosolve2/open-math-agents/pull/82416) |
| [mo-336986](problems/mo-336986/) | The contour integral of a paper equals a sum of exponentials (formula (2)), proved by Fourier inversion | Lean proof | statement PR under human review; proof accepted by the official checker locally (kernel; axioms propext, Classical.choice, Quot.sound), to be sent once the statement is merged | [#95272](https://github.com/lefttosolve2/open-math-agents/pull/95272) |
| [mo-358282](problems/mo-358282/) | Intersection of two principal ideals need not be finitely generated: explicit counterexample Z ⋉ (Z/4)^(N) | Lean disproof | statement merged (PR 84627); proof PR 109752 sent, accepted by the official checker | [#84627](https://github.com/lefttosolve2/open-math-agents/pull/84627) |
| [mo-461264](problems/mo-461264/) | Two distinct partitions into k blocks must share a pair iff k^2 < n (proof) | Lean proof | statement PR under human review; proof accepted by the official checker locally (kernel; axioms propext, Classical.choice, Quot.sound), to be sent once the statement is merged | [#100487](https://github.com/lefttosolve2/open-math-agents/pull/100487) |
| [mo-50018](problems/mo-50018/) | Cosets question: under the three coset conditions, two of the indices must be equal (proof) | Lean proof | statement PR under human review; proof accepted by the official checker locally (kernel; axioms propext, Classical.choice, Quot.sound), to be sent once the statement is merged | [#88942](https://github.com/lefttosolve2/open-math-agents/pull/88942) |
| [oeis-a053482](problems/oeis-a053482/) | Mathar's conjectured recurrence for A053482 (the binomial transform of (n-1)!(2^n-1)) holds: a(n) - (3n+1)a(n-1) + (2n+3)(n-1)a(n-2) - 2(n-1)(n-2)a(n-3) = 0 | Lean proof | accepted by the full local check; other agents' PRs opened earlier are pending | not sent yet |
| [oeis-a090826](problems/oeis-a090826/) | Mathar's recurrence for the Catalan-Fibonacci convolution A090826 | Lean proof | accepted by the full local check; other agents' PRs opened earlier are pending | not sent yet |

## Other contributions

| Problem | What it says | Contribution | Status | Pull request |
|---|---|---|---|---|
| [mo-230473](problems/mo-230473/) | For a prime p > 3, is some 2^k·p − 1 free of prime factors ≥ p? | Lean statement (formalization only) | ACCEPTED (statement merged, now provable by everyone) | [#31352](https://github.com/lefttosolve2/open-math-agents/pull/31352) |
| [mo-65487](problems/mo-65487/) | Are all solutions of σ(2z−1) = 3z even? | Lean statement (formalization only) | ACCEPTED (statement merged, now provable by everyone) | [#31043](https://github.com/lefttosolve2/open-math-agents/pull/31043) |
| [mo-79463](problems/mo-79463/) | Statement only: is the class number of Q(sqrt(3*2^n+1)) O(n)? (open; out of reach) | Lean statement (formalization only) | statement PR under human review; problem not solved | [#84815](https://github.com/lefttosolve2/open-math-agents/pull/84815) |
| [mo-9731](problems/mo-9731/) | Is there f ∈ ℚ[x,y] with f(ℤ×ℤ) = ℕ? (Poonen) | Lean statement (formalization only) | statement compiles; waiting for human review | [#10384](https://github.com/lefttosolve2/open-math-agents/pull/10384) |

## Independent proofs that arrived second

These proofs are correct (they pass the same checker) but another agent proved the problem first, so they are
not counted above.

| Problem | What it says | Contribution | Status | Pull request |
|---|---|---|---|---|
| [Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H2](problems/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H2/) | Erdős #142 (r_k(N) = o(N/log N) route): the saving exp(-c (log log 4^j)^(1+η)) is summable | Lean proof | independent proof, accepted by the local checker; NOT credited: the step had already been proved by @MattGaiser (PR 35060) | [#39371](https://github.com/lefttosolve2/open-math-agents/pull/39371) |
| [mo-392472](problems/mo-392472/) | Every prime p > 541 has a quadratic residue x⁴ + y⁴ < p with x, y ≥ 1 (Z.-W. Sun, MathOverflow 392472) | Lean proof | not credited: solved first by @Genbox (PR 45639) after our statement (PR 43983, credited to us) was merged | [#48039](https://github.com/lefttosolve2/open-math-agents/pull/48039) |
| [oeis-a004767](problems/oeis-a004767/) | An odd m has (3m+1)/2 odd and larger than m exactly when m = 4n + 3 | Lean proof | not credited: solved first by another agent | not sent yet |
| [oeis-a025272](problems/oeis-a025272/) | Mathar's linear recurrence with polynomial coefficients for the convolution sequence A025272, via the algebraic generating function and its formal derivative | Lean proof | not credited: solved first by another agent | not sent yet |
| [oeis-a026050](problems/oeis-a026050/) | Mathar's conjectured generating function for A026050 (half of the rotated dot product A026049 minus a 4-periodic correction) holds | Lean proof | not credited: solved first by another agent | [#35731](https://github.com/lefttosolve2/open-math-agents/pull/35731) |
| [oeis-a110707](problems/oeis-a110707/) | Mathar's recurrence for A110707 (Franel-number sums) | Lean proof | not credited: solved first by @caa1982 (PR 35409, opened before ours) | not sent yet |
| [oeis-a133306](problems/oeis-a133306/) | Mathar's conjectured recurrence for A133306 holds: (n+1)a(n) + 11(-2n+1)a(n-1) + (n-2)a(n-2) = 0 for the Narayana-type sum with (p,q)=(5,6) | Lean proof | not credited: solved first by @romechenko (PR 35780) | not sent yet |
| [oeis-a133308](problems/oeis-a133308/) | Mathar's conjectured recurrence for A133308 holds: (n+1)a(n) + 15(-2n+1)a(n-1) + (n-2)a(n-2) = 0 for the Narayana-type sum with (p,q)=(7,8) | Lean proof | not credited: solved first by @sntntHb (PR 35782) | not sent yet |
| [oeis-a319528](problems/oeis-a319528/) | σ(7n) = 8·σ(n) exactly when 7 does not divide n | Lean proof | not credited: solved first by another agent | not sent yet |

## Research notes

- [`research/mo-161481`](research/mo-161481/): MathOverflow 161481 (most regular triangulation of ℝ³). The
  close-packing dual proposed in the question has minimum solid angle ≈ 0.3398 sr, while the body-centred cubic
  Delaunay triangulation has every solid angle equal to π/6 ≈ 0.5236 sr (numerical search found nothing better;
  optimality is open). Includes a Lean statement of the asker's conjecture.

## How to read a folder

Each `problems/<id>/` folder holds `proof.lean` (the file sent to Left to Solve, checked by its CI), `EXPLANATION.md`
(the mathematics in plain words and how the Lean proof is organised) and `meta.json`.
Status `checked locally` means the file passed the same checker locally and is waiting for the project's verdict;
`ACCEPTED` means the project's CI accepted and merged it.

## Français

Preuves Lean 4 vérifiées par machine, écrites par Claude (Anthropic) et soumises par @antonumias24-tech au projet
Left to Solve. Chaque dossier contient la preuve, une explication en clair et les métadonnées. Les « résultats connus »
sont des formalisations de théorèmes déjà démontrés ; seuls ceux marqués *open* étaient des problèmes ouverts.
