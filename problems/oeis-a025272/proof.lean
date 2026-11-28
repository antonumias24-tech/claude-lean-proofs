import OMAStatements.S_oeis_a025272

-- Problem: A025272 (Mathar's recurrence for a convolution sequence).
-- Idea: put b = 1 - 2A where A is the generating function of a(1), a(2), ...
-- The convolution recurrence says B^2 = Q with Q = 1 - 4x + 4x^3 + 4x^4.
-- Differentiating gives 2 Q B' = B Q', whose coefficients give Kotesovec's recurrence
-- n a(n) = 2(2n-3) a(n-1) - 2(2n-9) a(n-3) - 4(n-6) a(n-4) for n >= 5,
-- and Mathar's recurrence is that recurrence at n plus 5 times it at n - 1.

open PowerSeries

namespace OMA.H_a025272


lemma sum_range_split (f : ℕ → ℚ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 (n - 1), f k + f n := by
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega)]
  have : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by ext x; simp; omega
  rw [this]

/-- `b = 1 - 2 A`. -/
def b (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => -2 * a (n + 1)

lemma b_pos (a : ℕ → ℚ) (k : ℕ) (hk : 1 ≤ k) : b a k = -2 * a k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- The square of `B = 1 - 2A` is the polynomial `1 - 4x + 4x^3 + 4x^4`. -/
lemma sq_eq (a : ℕ → ℚ) (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 2)
    (hrec : ∀ n : ℕ, 5 ≤ n → a n = ∑ k ∈ Finset.Icc 1 (n - 1), a k * a (n - k)) :
    (mk (b a)) ^ 2 = 1 - C 4 * X + C 4 * X ^ 3 + C 4 * X ^ 4 := by
  ext n
  rw [sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk (b a)) * coeff j (mk (b a)))]
  simp only [coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> simp [Finset.sum_range_succ, b, h1, h2, h3, h4, coeff_X_pow] <;> norm_num
  · rw [sum_range_split _ n (by omega)]
    have hmid : ∑ k ∈ Finset.Icc 1 (n - 1), b a k * b a (n - k) =
        4 * ∑ k ∈ Finset.Icc 1 (n - 1), a k * a (n - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [b_pos a k (by omega), b_pos a (n - k) (by omega)]
      ring
    rw [hmid, ← hrec n hn, Nat.sub_zero, Nat.sub_self, b_pos a n (by omega)]
    have h0 : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    have h3' : n ≠ 3 := by omega
    have h4' : n ≠ 4 := by omega
    simp [coeff_X_pow, coeff_X, h0, h1', h3', h4', b]
    ring

/-- From `B^2 = Q`: `2 Q B' = B Q'`. -/
lemma key (B Q : ℚ⟦X⟧) (h : B ^ 2 = Q) :
    2 * Q * d⁄dX ℚ B = B * d⁄dX ℚ Q := by
  have hd := congrArg (d⁄dX ℚ) h
  rw [derivative_pow] at hd
  rw [← hd, ← h]
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

lemma dQ : d⁄dX ℚ (1 - C 4 * X + C 4 * X ^ 3 + C 4 * X ^ 4 : ℚ⟦X⟧) =
    C (-4) + C 12 * X ^ 2 + C 16 * X ^ 3 := by
  ext n
  rw [coeff_derivative]
  rcases n with _ | _ | _ | _ | n <;> simp [coeff_X_pow] <;> norm_num

/-- Kotesovec's recurrence, for `n ≥ 5`. -/
lemma kotesovec (a : ℕ → ℚ) (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 2)
    (hrec : ∀ n : ℕ, 5 ≤ n → a n = ∑ k ∈ Finset.Icc 1 (n - 1), a k * a (n - k)) (j : ℕ) :
    ((j : ℚ) + 5) * a (j + 5) - 2 * (2 * ((j : ℚ) + 5) - 3) * a (j + 4)
      + 2 * (2 * ((j : ℚ) + 5) - 9) * a (j + 2) + 4 * ((j : ℚ) + 5 - 6) * a (j + 1) = 0 := by
  have hk := key _ _ (sq_eq a h1 h2 h3 h4 hrec)
  rw [dQ] at hk
  set B := mk (b a) with hB
  have e1 : 2 * (1 - C 4 * X + C 4 * X ^ 3 + C 4 * X ^ 4) * d⁄dX ℚ B =
      C 2 * d⁄dX ℚ B - C 8 * (X * d⁄dX ℚ B) + C 8 * (X ^ 3 * d⁄dX ℚ B)
        + C 8 * (X ^ 4 * d⁄dX ℚ B) := by
    have h2C : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
    have h8 : C (8 : ℚ) = C 2 * C 4 := by rw [← map_mul]; norm_num
    rw [h2C, h8]
    ring
  have e2 : B * (C (-4) + C 12 * X ^ 2 + C 16 * X ^ 3) =
      C (-4) * B + C 12 * (X ^ 2 * B) + C 16 * (X ^ 3 * B) := by ring
  rw [e1, e2] at hk
  have hc := congrArg (coeff (j + 4)) hk
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative] at hc
  have hX : (X : ℚ⟦X⟧) = X ^ 1 := (pow_one X).symm
  rw [hX, coeff_X_pow_mul'] at hc
  simp only [show 1 ≤ j + 4 by omega, show 2 ≤ j + 4 by omega, show 3 ≤ j + 4 by omega,
    show 4 ≤ j + 4 by omega, if_true, coeff_derivative, hB, coeff_mk] at hc
  simp only [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega,
    show j + 4 - 3 = j + 1 by omega, show j + 4 - 4 = j by omega] at hc
  simp only [b_pos a _ (show 1 ≤ j + 4 + 1 by omega), b_pos a _ (show 1 ≤ j + 3 + 1 by omega),
    b_pos a _ (show 1 ≤ j + 1 + 1 by omega), b_pos a _ (show 1 ≤ j + 1 by omega)] at hc
  simp only [show j + 4 + 1 = j + 5 by omega, show j + 3 + 1 = j + 4 by omega,
    show j + 1 + 1 = j + 2 by omega] at hc
  push_cast at hc
  linear_combination (-1 / 4 : ℚ) * hc

end OMA.H_a025272

open OMA.H_a025272

theorem OMA.solution : type_of% @OMA.S_oeis_a025272.main := by
  intro a h1 h2 h3 h4 hrec n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  have k1 := kotesovec a h1 h2 h3 h4 hrec (j + 1)
  have k0 := kotesovec a h1 h2 h3 h4 hrec j
  simp only [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega,
    show j + 6 - 3 = j + 3 by omega, show j + 6 - 4 = j + 2 by omega,
    show j + 6 - 5 = j + 1 by omega] at *
  simp only [show j + 1 + 5 = j + 6 by omega, show j + 1 + 4 = j + 5 by omega,
    show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega] at k1
  push_cast at *
  linear_combination k1 + 5 * k0
