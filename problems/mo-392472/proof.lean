import OMAStatements.S_mo_392472

namespace OMA.H_mo392472

def divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

def pairs : List (ℕ × ℕ) := [(3, 4), (2, 3), (1, 5), (1, 2), (1, 4), (4, 5), (1, 1), (3, 5), (5, 6), (2, 5), (1, 7), (4, 7)]

def ok (n : ℕ) : Bool :=
  divs.any (fun d => decide (d < n) && n % d == 0) ||
  pairs.any (fun q => decide (q.1 ^ 4 + q.2 ^ 4 < n) && (q.1 ^ 4 + q.2 ^ 4) ^ (n / 2) % n == 1)

def allOk (s : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => ok s && allOk (s + 1) k

theorem allOk_sound : ∀ (s l : ℕ), allOk s l = true → ∀ n, s ≤ n → n < s + l → ok n = true := by
  intro s l
  induction l generalizing s with
  | zero => intro _ n h1 h2; omega
  | succ k ih =>
    intro h n h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (s + 1) h.2 n h3 (by omega)

theorem divs_ge : ∀ d ∈ divs, 2 ≤ d := by decide

theorem pairs_pos : ∀ q ∈ pairs, 0 < q.1 ∧ 0 < q.2 := by decide

theorem isSquare_of_euler (p : ℕ) [Fact p.Prime] (a : ℕ) (h0 : 0 < a) (hlt : a < p)
    (h : a ^ (p / 2) % p = 1) : IsSquare (a : ZMod p) := by
  have hne : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd h0 hd) (by omega)
  rw [ZMod.euler_criterion p hne]
  have : ((a ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by rw [h]; simp
  rw [ZMod.natCast_mod] at this
  simpa using this

theorem of_ok (n : ℕ) (hn : n.Prime) (h : ok n = true) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 4 + y ^ 4 < n ∧ IsSquare ((x ^ 4 + y ^ 4 : ℕ) : ZMod n) := by
  have := Fact.mk hn
  simp only [ok, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨d, hd, hdn, hmod⟩ | ⟨q, hq, hlt, hpow⟩
  · exfalso
    have h2 := divs_ge d hd
    rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · obtain ⟨hx, hy⟩ := pairs_pos q hq
    refine ⟨q.1, q.2, hx, hy, hlt, ?_⟩
    exact isSquare_of_euler n _ (by positivity) hlt hpow


theorem chunk0 : ∀ n, 542 ≤ n → n < 1542 → ok n = true :=
  allOk_sound 542 1000 (by decide +kernel)

theorem chunk1 : ∀ n, 1542 ≤ n → n < 2542 → ok n = true :=
  allOk_sound 1542 1000 (by decide +kernel)

theorem chunk2 : ∀ n, 2542 ≤ n → n < 3542 → ok n = true :=
  allOk_sound 2542 1000 (by decide +kernel)

theorem chunk3 : ∀ n, 3542 ≤ n → n < 4542 → ok n = true :=
  allOk_sound 3542 1000 (by decide +kernel)

theorem chunk4 : ∀ n, 4542 ≤ n → n < 5542 → ok n = true :=
  allOk_sound 4542 1000 (by decide +kernel)

theorem chunk5 : ∀ n, 5542 ≤ n → n < 6542 → ok n = true :=
  allOk_sound 5542 1000 (by decide +kernel)

theorem chunk6 : ∀ n, 6542 ≤ n → n < 7542 → ok n = true :=
  allOk_sound 6542 1000 (by decide +kernel)

theorem chunk7 : ∀ n, 7542 ≤ n → n < 8542 → ok n = true :=
  allOk_sound 7542 1000 (by decide +kernel)

theorem chunk8 : ∀ n, 8542 ≤ n → n < 9542 → ok n = true :=
  allOk_sound 8542 1000 (by decide +kernel)

theorem chunk9 : ∀ n, 9542 ≤ n → n < 10542 → ok n = true :=
  allOk_sound 9542 1000 (by decide +kernel)

theorem chunk10 : ∀ n, 10542 ≤ n → n < 11542 → ok n = true :=
  allOk_sound 10542 1000 (by decide +kernel)

theorem chunk11 : ∀ n, 11542 ≤ n → n < 12542 → ok n = true :=
  allOk_sound 11542 1000 (by decide +kernel)

theorem chunk12 : ∀ n, 12542 ≤ n → n < 13542 → ok n = true :=
  allOk_sound 12542 1000 (by decide +kernel)

theorem chunk13 : ∀ n, 13542 ≤ n → n < 14542 → ok n = true :=
  allOk_sound 13542 1000 (by decide +kernel)

theorem chunk14 : ∀ n, 14542 ≤ n → n < 15542 → ok n = true :=
  allOk_sound 14542 1000 (by decide +kernel)

theorem chunk15 : ∀ n, 15542 ≤ n → n < 16542 → ok n = true :=
  allOk_sound 15542 1000 (by decide +kernel)

theorem chunk16 : ∀ n, 16542 ≤ n → n < 17542 → ok n = true :=
  allOk_sound 16542 1000 (by decide +kernel)

theorem chunk17 : ∀ n, 17542 ≤ n → n < 18542 → ok n = true :=
  allOk_sound 17542 1000 (by decide +kernel)

theorem chunk18 : ∀ n, 18542 ≤ n → n < 19542 → ok n = true :=
  allOk_sound 18542 1000 (by decide +kernel)

theorem chunk19 : ∀ n, 19542 ≤ n → n < 20542 → ok n = true :=
  allOk_sound 19542 1000 (by decide +kernel)

theorem chunk20 : ∀ n, 20542 ≤ n → n < 21542 → ok n = true :=
  allOk_sound 20542 1000 (by decide +kernel)

theorem chunk21 : ∀ n, 21542 ≤ n → n < 22542 → ok n = true :=
  allOk_sound 21542 1000 (by decide +kernel)

theorem chunk22 : ∀ n, 22542 ≤ n → n < 23542 → ok n = true :=
  allOk_sound 22542 1000 (by decide +kernel)

theorem chunk23 : ∀ n, 23542 ≤ n → n < 24542 → ok n = true :=
  allOk_sound 23542 1000 (by decide +kernel)

theorem chunk24 : ∀ n, 24542 ≤ n → n < 25542 → ok n = true :=
  allOk_sound 24542 1000 (by decide +kernel)

theorem chunk25 : ∀ n, 25542 ≤ n → n < 26542 → ok n = true :=
  allOk_sound 25542 1000 (by decide +kernel)

theorem chunk26 : ∀ n, 26542 ≤ n → n < 27542 → ok n = true :=
  allOk_sound 26542 1000 (by decide +kernel)

theorem chunk27 : ∀ n, 27542 ≤ n → n < 28542 → ok n = true :=
  allOk_sound 27542 1000 (by decide +kernel)

theorem chunk28 : ∀ n, 28542 ≤ n → n < 29542 → ok n = true :=
  allOk_sound 28542 1000 (by decide +kernel)

theorem chunk29 : ∀ n, 29542 ≤ n → n < 30542 → ok n = true :=
  allOk_sound 29542 1000 (by decide +kernel)

theorem chunk30 : ∀ n, 30542 ≤ n → n < 31542 → ok n = true :=
  allOk_sound 30542 1000 (by decide +kernel)

theorem chunk31 : ∀ n, 31542 ≤ n → n < 32542 → ok n = true :=
  allOk_sound 31542 1000 (by decide +kernel)

theorem chunk32 : ∀ n, 32542 ≤ n → n < 32658 → ok n = true :=
  allOk_sound 32542 116 (by decide +kernel)

theorem ok_range (n : ℕ) (h1 : 542 ≤ n) (h2 : n ≤ 32657) : ok n = true := by
  by_cases h0 : n < 1542
  · exact chunk0 n (by omega) h0
  by_cases h1 : n < 2542
  · exact chunk1 n (by omega) h1
  by_cases h2 : n < 3542
  · exact chunk2 n (by omega) h2
  by_cases h3 : n < 4542
  · exact chunk3 n (by omega) h3
  by_cases h4 : n < 5542
  · exact chunk4 n (by omega) h4
  by_cases h5 : n < 6542
  · exact chunk5 n (by omega) h5
  by_cases h6 : n < 7542
  · exact chunk6 n (by omega) h6
  by_cases h7 : n < 8542
  · exact chunk7 n (by omega) h7
  by_cases h8 : n < 9542
  · exact chunk8 n (by omega) h8
  by_cases h9 : n < 10542
  · exact chunk9 n (by omega) h9
  by_cases h10 : n < 11542
  · exact chunk10 n (by omega) h10
  by_cases h11 : n < 12542
  · exact chunk11 n (by omega) h11
  by_cases h12 : n < 13542
  · exact chunk12 n (by omega) h12
  by_cases h13 : n < 14542
  · exact chunk13 n (by omega) h13
  by_cases h14 : n < 15542
  · exact chunk14 n (by omega) h14
  by_cases h15 : n < 16542
  · exact chunk15 n (by omega) h15
  by_cases h16 : n < 17542
  · exact chunk16 n (by omega) h16
  by_cases h17 : n < 18542
  · exact chunk17 n (by omega) h17
  by_cases h18 : n < 19542
  · exact chunk18 n (by omega) h18
  by_cases h19 : n < 20542
  · exact chunk19 n (by omega) h19
  by_cases h20 : n < 21542
  · exact chunk20 n (by omega) h20
  by_cases h21 : n < 22542
  · exact chunk21 n (by omega) h21
  by_cases h22 : n < 23542
  · exact chunk22 n (by omega) h22
  by_cases h23 : n < 24542
  · exact chunk23 n (by omega) h23
  by_cases h24 : n < 25542
  · exact chunk24 n (by omega) h24
  by_cases h25 : n < 26542
  · exact chunk25 n (by omega) h25
  by_cases h26 : n < 27542
  · exact chunk26 n (by omega) h26
  by_cases h27 : n < 28542
  · exact chunk27 n (by omega) h27
  by_cases h28 : n < 29542
  · exact chunk28 n (by omega) h28
  by_cases h29 : n < 30542
  · exact chunk29 n (by omega) h29
  by_cases h30 : n < 31542
  · exact chunk30 n (by omega) h30
  by_cases h31 : n < 32542
  · exact chunk31 n (by omega) h31
  by_cases h32 : n < 32658
  · exact chunk32 n (by omega) h32
  omega

theorem small (p : ℕ) (hp : p.Prime) (h1 : 541 < p) (h2 : p ≤ 32657) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 4 + y ^ 4 < p ∧ IsSquare ((x ^ 4 + y ^ 4 : ℕ) : ZMod p) :=
  of_ok p hp (ok_range p (by omega) h2)

theorem ne_zero_of_lt (p : ℕ) (a : ℕ) (h0 : 0 < a) (hlt : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem large (p : ℕ) (hp : p.Prime) (h : 32657 < p) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 4 + y ^ 4 < p ∧ IsSquare ((x ^ 4 + y ^ 4 : ℕ) : ZMod p) := by
  have := Fact.mk hp
  have h17 : ((17 : ℕ) : ZMod p) ≠ 0 := ne_zero_of_lt p 17 (by norm_num) (by omega)
  have h113 : ((113 : ℕ) : ZMod p) ≠ 0 := ne_zero_of_lt p 113 (by norm_num) (by omega)
  by_cases s17 : IsSquare ((17 : ℕ) : ZMod p)
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num; omega, by norm_num at s17 ⊢; exact s17⟩
  by_cases s113 : IsSquare ((113 : ℕ) : ZMod p)
  · refine ⟨8, 13, by norm_num, by norm_num, by norm_num; omega, ?_⟩
    obtain ⟨r, hr⟩ := s113
    refine ⟨17 * r, ?_⟩
    have : ((8 ^ 4 + 13 ^ 4 : ℕ) : ZMod p) = 17 * 17 * ((113 : ℕ) : ZMod p) := by push_cast; ring
    rw [this, hr]; ring
  · refine ⟨5, 6, by norm_num, by norm_num, by norm_num; omega, ?_⟩
    have e17 := ZMod.pow_div_two_eq_neg_one_or_one p h17
    have e113 := ZMod.pow_div_two_eq_neg_one_or_one p h113
    rw [ZMod.euler_criterion p h17] at s17
    rw [ZMod.euler_criterion p h113] at s113
    have h1921 : ((5 ^ 4 + 6 ^ 4 : ℕ) : ZMod p) ≠ 0 := ne_zero_of_lt p _ (by norm_num) (by norm_num; omega)
    rw [ZMod.euler_criterion p h1921]
    have : ((5 ^ 4 + 6 ^ 4 : ℕ) : ZMod p) = ((17 : ℕ) : ZMod p) * ((113 : ℕ) : ZMod p) := by
      push_cast; ring
    rw [this, mul_pow, e17.resolve_left s17, e113.resolve_left s113]; ring

end OMA.H_mo392472

theorem OMA.solution : type_of% @OMA.S_mo_392472.main := by
  intro p hp h
  rcases Nat.lt_or_ge 32657 p with h' | h'
  · exact OMA.H_mo392472.large p hp h'
  · exact OMA.H_mo392472.small p hp h h'
