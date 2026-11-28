import OMAStatements.S_oeis_a090826
import Mathlib

/-! A090826 = Catalan * Fibonacci (convolution). Since fib(k+2) = fib(k+1) + fib(k), only boundary terms survive:
a(n+2) = a(n+1) + a(n) + C(n+1). With (n+2) C(n+1) = 2(2n+1) C(n), Mathar recurrence is
(n+3)[a(n+3)-a(n+2)-a(n+1)] - (4n+6)[a(n+2)-a(n+1)-a(n)] = 0, expanded. -/

namespace OMA.H_a090826

open Finset OMA.S_oeis_a090826

/-- Fibonacci recurrence lifted to the convolution: a(n+2) = a(n+1) + a(n) + C(n+1). -/
lemma conv (n : ℕ) : a (n + 2) = a (n + 1) + a n + catalan (n + 1) := by
  unfold a
  rw [sum_range_succ, sum_range_succ, sum_range_succ (fun j => catalan j * Nat.fib (n + 1 - j))]
  simp only [Nat.sub_self, Nat.fib_zero, mul_zero, add_zero,
    show n + 2 - (n + 1) = 1 by omega, Nat.fib_one, mul_one]
  have h : ∀ j ∈ range (n + 1), catalan j * Nat.fib (n + 2 - j) =
      catalan j * Nat.fib (n + 1 - j) + catalan j * Nat.fib (n - j) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [show n + 2 - j = (n - j) + 2 by omega, Nat.fib_add_two, show n + 1 - j = (n - j) + 1 by omega]
    ring
  rw [sum_congr rfl h, sum_add_distrib]

/-- (n+2) C(n+1) = 2 (2n+1) C(n). -/
lemma cat_rec (n : ℕ) : ((n : ℤ) + 2) * catalan (n + 1) = 2 * (2 * (n : ℤ) + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have h1' : ((n : ℤ) + 2) * catalan (n + 1) = (n + 1).centralBinom := by exact_mod_cast h1
  have h2' : ((n : ℤ) + 1) * catalan n = n.centralBinom := by exact_mod_cast h2
  have h3' : ((n : ℤ) + 1) * (n + 1).centralBinom = 2 * (2 * (n : ℤ) + 1) * n.centralBinom := by
    exact_mod_cast h3
  have hn : ((n : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination ((n : ℤ) + 1) * h1' + h3' - 2 * (2 * (n : ℤ) + 1) * h2'

end OMA.H_a090826

open OMA.H_a090826 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090826.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
  have c1 := conv (m + 1)
  have c0 := conv m
  have r := cat_rec (m + 1)
  have c1' : (OMA.S_oeis_a090826.a (m + 3) : ℤ) = OMA.S_oeis_a090826.a (m + 2) + OMA.S_oeis_a090826.a (m + 1) + catalan (m + 2) := by
    exact_mod_cast c1
  have c0' : (OMA.S_oeis_a090826.a (m + 2) : ℤ) = OMA.S_oeis_a090826.a (m + 1) + OMA.S_oeis_a090826.a m + catalan (m + 1) := by
    exact_mod_cast c0
  push_cast at r ⊢
  linear_combination ((m : ℤ) + 3) * c1' - (4 * (m : ℤ) + 6) * c0' + r
