import OMAStatements.S_oeis_a053482
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


/-! A053482: a(n) = 2 v(n) - u(n) with u(n) = sum C(n,k) k! and v(n) = sum C(n,k) k! 2^k.
These satisfy u(n+1) = (n+1) u(n) + 1 and v(n+1) = 2 (n+1) v(n) + 1, and Mathar recurrence is an explicit
linear combination of these six first-order relations (coefficients found with a computer algebra system). -/

namespace OMA.H_a053482

open Finset

/-- u(n) = Σ C(n,k) k!  (arrangements). -/
def u (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (k.factorial : ℤ)

/-- v(n) = Σ C(n,k) k! 2^k. -/
def v (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (k.factorial : ℤ) * 2 ^ k

lemma a_eq (n : ℕ) : OMA.S_oeis_a053482.a n = 2 * v n - u n := by
  unfold OMA.S_oeis_a053482.a u v
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  ring

lemma step (m k : ℕ) :
    (((m + 1).choose (k + 1) : ℕ) : ℤ) * (((k + 1).factorial : ℕ) : ℤ) =
      ((m : ℤ) + 1) * ((m.choose k : ℕ) : ℤ) * ((k.factorial : ℕ) : ℤ) := by
  have h := Nat.add_one_mul_choose_eq m k
  rw [Nat.factorial_succ]
  have h' : ((m + 1 : ℕ) : ℤ) * (m.choose k : ℤ) = ((m + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  linear_combination -(k.factorial : ℤ) * h'

lemma u_rec (m : ℕ) : u (m + 1) = ((m : ℤ) + 1) * u m + 1 := by
  unfold u
  rw [sum_range_succ', mul_sum]
  simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one]
  congr 1
  exact sum_congr rfl (fun k _ => by rw [step]; ring)

lemma v_rec (m : ℕ) : v (m + 1) = 2 * ((m : ℤ) + 1) * v m + 1 := by
  unfold v
  rw [sum_range_succ', mul_sum]
  simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
  congr 1
  exact sum_congr rfl (fun k _ => by rw [pow_succ, ← mul_assoc, step]; ring)

end OMA.H_a053482

open OMA.H_a053482 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053482.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, a_eq, a_eq, a_eq, a_eq]
  have hu2 := u_rec (m + 2)
  have hu1 := u_rec (m + 1)
  have hu0 := u_rec m
  have hv2 := v_rec (m + 2)
  have hv1 := v_rec (m + 1)
  have hv0 := v_rec m
  push_cast at *
  linear_combination -hu2 + (2 * (m : ℤ) + 7) * hu1 + (-2 * (m : ℤ) - 4) * hu0 +
    2 * hv2 + (-2 * (m : ℤ) - 8) * hv1 + (2 * (m : ℤ) + 4) * hv0
