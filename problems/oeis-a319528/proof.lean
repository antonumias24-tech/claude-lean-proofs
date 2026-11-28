import OMAStatements.S_oeis_a319528

-- A319528: sigma(7n) = 8 sigma(n) iff 7 does not divide n.
-- Proof: write n = 7^e m with 7 not dividing m; sigma is multiplicative, and
-- sigma(p^(e+1)) = 1 + p sigma(p^e) equals (p+1) sigma(p^e) iff sigma(p^e) = 1 iff e = 0.

namespace OMA.A319528

lemma geom (p e : ℕ) :
    ∑ k ∈ Finset.range (e + 2), p ^ k = 1 + p * ∑ k ∈ Finset.range (e + 1), p ^ k := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma key (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.sigma 1 (p * n) = (p + 1) * ArithmeticFunction.sigma 1 n ↔ ¬ p ∣ n := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hcop : ∀ k, Nat.Coprime (p ^ k) m := fun k =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hσm := ArithmeticFunction.sigma_pos 1 m hm0
  rw [← mul_assoc, ← pow_succ',
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
    ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, geom]
  have hdiv : p ∣ p ^ e * m ↔ 1 ≤ e := by
    constructor
    · intro h
      by_contra he
      have he0 : e = 0 := by omega
      subst he0
      rw [pow_zero, one_mul] at h
      exact hm h
    · intro he
      exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
  have hS1 : ∑ k ∈ Finset.range (e + 1), p ^ k = 1 ↔ e = 0 := by
    constructor
    · intro h
      by_contra he
      have h2 : ∑ k ∈ Finset.range 2, p ^ k ≤ ∑ k ∈ Finset.range (e + 1), p ^ k :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      rw [Finset.sum_range_succ, Finset.sum_range_one, h] at h2
      have := hp.two_le
      rw [pow_zero, pow_one] at h2
      omega
    · rintro rfl
      simp
  rw [hdiv]
  constructor
  · intro h
    have h1 : (1 + p * ∑ k ∈ Finset.range (e + 1), p ^ k) =
        (p + 1) * ∑ k ∈ Finset.range (e + 1), p ^ k :=
      Nat.eq_of_mul_eq_mul_right hσm (h.trans (by ring))
    have h3 : 1 + p * ∑ k ∈ Finset.range (e + 1), p ^ k =
        (∑ k ∈ Finset.range (e + 1), p ^ k) + p * ∑ k ∈ Finset.range (e + 1), p ^ k := by
      rw [h1]; ring
    have h4 := hS1.1 (Nat.add_right_cancel h3).symm
    omega
  · intro he
    rw [hS1.2 (by omega)]
    ring

end OMA.A319528

theorem OMA.solution : type_of% @OMA.S_oeis_a319528.main := by
  intro n hn
  simpa using OMA.A319528.key 7 (by norm_num) n hn
