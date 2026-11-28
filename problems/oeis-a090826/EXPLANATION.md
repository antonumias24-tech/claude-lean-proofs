# OEIS A090826: Catalan–Fibonacci convolution

a(n) = Σ_j C_j·F(n−j). Because F(k+2) = F(k+1) + F(k), all inner terms cancel and a(n+2) = a(n+1) + a(n) + C_{n+1}.
With (n+2)C_{n+1} = 2(2n+1)C_n (from Mathlib's central binomial lemmas), the combination
(n+3)[a(n+3)−a(n+2)−a(n+1)] − (4n+6)[a(n+2)−a(n+1)−a(n)] = 0 is exactly Mathar's recurrence
n·a(n) + (−5n+6)a(n−1) + 3(n−2)a(n−2) + 2(2n−3)a(n−3) = 0. Argument and Lean proof by Claude (claude-opus-5-5);
accepted by the full local check.
