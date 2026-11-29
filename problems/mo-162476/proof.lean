import OMAStatements.S_mo_162476
import Mathlib

/-!
Solution of MO 162476 for every prime `p` (in fact for every odd `n = 2k + 1`, plus `n = 2`).
With `f` the centred representative of `ℤ/n` and `h_c` three `{-1,0,1}`-patterns forming pointwise a
permutation of `(-1,0,1)` with zero sums, put `V_c(a,b) = 3(n f(a+b) + f(a+2b)) + h_c(a+b)`: each `V_c` has
zero row and column sums, and the three families together take every value in `[-M, M]`,
`M = (3n² - 1)/2`, exactly once. The array `A(i,j,l) = [i=0] V_0(j,l) + [j=0] V_1(i,l) + [l=0] V_2(i,j)`
then has line sums exactly the values `V_d(u,v)`.
-/

namespace OMA.H_mo162476

open Finset OMA.S_mo_162476

/-! ### The residue patterns -/

/-- Three `{-1,0,1}`-valued patterns, pointwise a permutation of `(-1, 0, 1)`, each of sum `0`. -/
def hv (c : Fin 3) (i : ℕ) : ℤ :=
  if i = 0 then ![-1, 0, 1] c else if i = 1 then ![0, 1, -1] c else if i = 2 then ![1, -1, 0] c
  else if i % 2 = 1 then ![-1, 0, 1] c else ![1, 0, -1] c

lemma hv_sum (c : Fin 3) (k : ℕ) (hk : 1 ≤ k) : ∑ i ∈ range (2 * k + 1), hv c i = 0 := by
  induction k, hk using Nat.le_induction with
  | base => fin_cases c <;> simp [Finset.sum_range_succ, hv]
  | succ k hk ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have e1 : hv c (2 * k + 1) = ![-1, 0, 1] c := by
      unfold hv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e2 : hv c (2 * k + 1 + 1) = ![1, 0, -1] c := by
      unfold hv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e1, e2]; fin_cases c <;> simp

lemma hv_bound (c : Fin 3) (i : ℕ) : -1 ≤ hv c i ∧ hv c i ≤ 1 := by
  unfold hv; split_ifs <;> fin_cases c <;> simp

lemma hv_inj {c c' : Fin 3} {i : ℕ} (h : hv c i = hv c' i) : c = c' := by
  unfold hv at h; split_ifs at h <;> fin_cases c <;> fin_cases c' <;> simp_all

lemma sum_id (k : ℕ) : ∑ i ∈ range (2 * k + 1), (i : ℤ) = (2 * k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    push_cast; ring

/-! ### The construction for `n = 2k + 1` -/

variable (k : ℕ)

/-- Centred representative of `x ∈ ℤ/(2k+1)`, in `[-k, k]`. -/
def f (x : ZMod (2 * k + 1)) : ℤ := (x.val : ℤ) - k

lemma zsum (φ : ℕ → ℤ) : ∑ x : ZMod (2 * k + 1), φ x.val = ∑ i ∈ range (2 * k + 1), φ i :=
  Fin.sum_univ_eq_sum_range φ (2 * k + 1)

lemma f_sum : ∑ x : ZMod (2 * k + 1), f k x = 0 := by
  unfold f
  rw [zsum k (fun i => (i : ℤ) - k), Finset.sum_sub_distrib, sum_id, sum_const, card_range]
  push_cast; ring

lemma f_bound (x : ZMod (2 * k + 1)) : -(k : ℤ) ≤ f k x ∧ f k x ≤ k := by
  unfold f
  have := ZMod.val_lt x
  constructor <;> omega

lemma f_inj {x y : ZMod (2 * k + 1)} (h : f k x = f k y) : x = y := by
  unfold f at h
  apply ZMod.val_injective
  omega

/-- The value attached to family `c` and position `(a, b)`. -/
def V (c : Fin 3) (a b : ZMod (2 * k + 1)) : ℤ :=
  3 * ((2 * k + 1) * f k (a + b) + f k (a + 2 * b)) + hv c (a + b).val

lemma two_inv : ((k : ZMod (2 * k + 1)) + 1) * 2 = 1 := by
  have h : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

/-- `t ↦ a + 2t` is a bijection of `ℤ/(2k+1)`. -/
def affEquiv (a : ZMod (2 * k + 1)) : ZMod (2 * k + 1) ≃ ZMod (2 * k + 1) where
  toFun t := a + 2 * t
  invFun s := ((k : ZMod (2 * k + 1)) + 1) * (s - a)
  left_inv t := by
    simp only
    linear_combination t * two_inv k
  right_inv s := by
    simp only
    linear_combination (s - a) * two_inv k

lemma hsum (hk : 1 ≤ k) (c : Fin 3) : ∑ x : ZMod (2 * k + 1), hv c x.val = 0 := by
  rw [zsum k (hv c)]; exact hv_sum c k hk

lemma V_sum_left (hk : 1 ≤ k) (c : Fin 3) (b : ZMod (2 * k + 1)) : ∑ t, V k c t b = 0 := by
  unfold V
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 : ∑ t : ZMod (2 * k + 1), f k (t + b) = 0 := by
    exact (Fintype.sum_equiv (Equiv.addRight b) _ (f k) (fun _ => rfl)).trans (f_sum k)
  have e2 : ∑ t : ZMod (2 * k + 1), f k (t + 2 * b) = 0 := by
    exact (Fintype.sum_equiv (Equiv.addRight (2 * b)) _ (f k) (fun _ => rfl)).trans (f_sum k)
  have e3 : ∑ t : ZMod (2 * k + 1), hv c (t + b).val = 0 := by
    exact (Fintype.sum_equiv (Equiv.addRight b) _ (fun x => hv c x.val) (fun _ => rfl)).trans (hsum k hk c)
  rw [e1, e2, e3]; ring

lemma V_sum_right (hk : 1 ≤ k) (c : Fin 3) (a : ZMod (2 * k + 1)) : ∑ t, V k c a t = 0 := by
  unfold V
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 : ∑ t : ZMod (2 * k + 1), f k (a + t) = 0 := by
    exact (Fintype.sum_equiv (Equiv.addLeft a) _ (f k) (fun _ => rfl)).trans (f_sum k)
  have e2 : ∑ t : ZMod (2 * k + 1), f k (a + 2 * t) = 0 := by
    exact (Fintype.sum_equiv (affEquiv k a) _ (f k) (fun _ => rfl)).trans (f_sum k)
  have e3 : ∑ t : ZMod (2 * k + 1), hv c (a + t).val = 0 := by
    exact (Fintype.sum_equiv (Equiv.addLeft a) _ (fun x => hv c x.val) (fun _ => rfl)).trans (hsum k hk c)
  rw [e1, e2, e3]; ring

lemma V_inj {c c' : Fin 3} {a b a' b' : ZMod (2 * k + 1)} (h : V k c a b = V k c' a' b') :
    c = c' ∧ a = a' ∧ b = b' := by
  unfold V at h
  obtain ⟨h1, h2⟩ := hv_bound c (a + b).val
  obtain ⟨h3, h4⟩ := hv_bound c' (a' + b').val
  obtain ⟨b1, b2⟩ := f_bound k (a + b)
  obtain ⟨b3, b4⟩ := f_bound k (a' + b')
  obtain ⟨b5, b6⟩ := f_bound k (a + 2 * b)
  obtain ⟨b7, b8⟩ := f_bound k (a' + 2 * b')
  generalize hF : f k (a + b) = F at *
  generalize hF' : f k (a' + b') = F' at *
  generalize hG : f k (a + 2 * b) = G at *
  generalize hG' : f k (a' + 2 * b') = G' at *
  generalize hH : hv c (a + b).val = H at *
  generalize hH' : hv c' (a' + b').val = H' at *
  generalize hX : (2 * (k : ℤ) + 1) * F + G = X at h
  generalize hX' : (2 * (k : ℤ) + 1) * F' + G' = X' at h
  have hHH : H = H' := by omega
  have hXX : X = X' := by omega
  subst hX hX'
  have hFF : F = F' := by
    rcases lt_trichotomy F F' with hl | hl | hl
    · nlinarith
    · exact hl
    · nlinarith
  have hGG : G = G' := by subst hFF; linarith
  subst hFF hGG
  have e1 : a + b = a' + b' := f_inj k (hF.trans hF'.symm)
  have e2 : a + 2 * b = a' + 2 * b' := f_inj k (hG.trans hG'.symm)
  have eb : b = b' := by linear_combination e2 - e1
  have ea : a = a' := by subst eb; linear_combination e1
  refine ⟨?_, ea, eb⟩
  rw [e1] at hH
  exact hv_inj (hH.trans (hHH.trans hH'.symm))

lemma V_bound (c : Fin 3) (a b : ZMod (2 * k + 1)) :
    -(3 * k * (2 * k + 2) + 1 : ℤ) ≤ V k c a b ∧ V k c a b ≤ 3 * k * (2 * k + 2) + 1 := by
  unfold V
  obtain ⟨h1, h2⟩ := hv_bound c (a + b).val
  obtain ⟨b1, b2⟩ := f_bound k (a + b)
  obtain ⟨b5, b6⟩ := f_bound k (a + 2 * b)
  have hk0 : (0 : ℤ) ≤ k := by positivity
  constructor <;> nlinarith

/-- Indicator of `0`. -/
def δ (x : ZMod (2 * k + 1)) : ℤ := if x.val = 0 then 1 else 0

lemma δ_sum : ∑ x : ZMod (2 * k + 1), δ k x = 1 := by
  unfold δ
  rw [zsum k (fun i => if i = 0 then (1 : ℤ) else 0), Finset.sum_ite_eq' (range (2 * k + 1)) 0]
  simp

/-- The array. -/
def A (i j l : ZMod (2 * k + 1)) : ℤ :=
  δ k i * V k 0 j l + δ k j * V k 1 i l + δ k l * V k 2 i j

lemma lineSum_eq (B : ZMod (2 * k + 1) → ZMod (2 * k + 1) → ZMod (2 * k + 1) → ℤ) (d : Fin 3)
    (u v : ZMod (2 * k + 1)) : lineSum (n := 2 * k + 1) B (d, u, v) =
      ∑ t : ZMod (2 * k + 1), (if d = 0 then B t u v else if d = 1 then B u t v else B u v t) :=
  rfl

lemma lineSum_A (hk : 1 ≤ k) (d : Fin 3) (u v : ZMod (2 * k + 1)) :
    lineSum (n := 2 * k + 1) (A k) (d, u, v) = V k d u v := by
  rw [lineSum_eq]
  unfold A
  fin_cases d
  · simp only [Fin.zero_eta, if_true, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      δ_sum, V_sum_left k hk, mul_zero, one_mul, add_zero]
  · simp only [Fin.mk_one, show ((1 : Fin 3) = 0) = False from by decide, if_false, if_true,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, δ_sum, V_sum_left k hk,
      V_sum_right k hk, mul_zero, one_mul, add_zero, zero_add]
  · simp only [Fin.reduceFinMk, show ((2 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 1) = False from by decide, if_false, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, δ_sum, V_sum_right k hk, mul_zero, one_mul, zero_add]

lemma odd_case (hk : 1 ≤ k) :
    ∃ B : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin (2 * k + 1) → ℤ, HasConsecutiveLineSums B := by
  have inj : Function.Injective (lineSum (n := 2 * k + 1) (A k)) := by
    rintro ⟨d, u, v⟩ ⟨d', u', v'⟩ h
    have h' : V k d u v = V k d' u' v' :=
      (lineSum_A k hk d u v).symm.trans (h.trans (lineSum_A k hk d' u' v'))
    obtain ⟨rfl, rfl, rfl⟩ := V_inj k h'
    rfl
  refine ⟨A k, inj, ?_⟩
  set M : ℤ := 3 * k * (2 * k + 2) + 1 with hM
  refine ⟨-M, ?_⟩
  have himg : Finset.univ.image (lineSum (n := 2 * k + 1) (A k)) = Finset.Icc (-M) M := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨⟨d, u, v⟩, -, rfl⟩ := hx
      rw [Finset.mem_Icc]
      have hb := V_bound k d u v
      rw [← lineSum_A k hk d u v] at hb
      exact hb
    · rw [Finset.card_image_of_injective _ inj, Int.card_Icc, Finset.card_univ,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have : M + 1 - -M = ((3 * ((2 * k + 1) * (2 * k + 1)) : ℕ) : ℤ) := by rw [hM]; push_cast; ring
      rw [this, Int.toNat_natCast]
  have hcoe : Set.range (lineSum (n := 2 * k + 1) (A k)) = Set.Icc (-M) M := by
    rw [← Finset.coe_Icc, ← himg, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hcoe]
  have e : -M + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 = M + 1 := by rw [hM]; push_cast; ring
  rw [e]
  ext x
  simp only [Set.mem_Icc, Set.mem_Ico]
  omega

/-- The `2 × 2 × 2` example of the question. -/
def cube2 : Fin 2 → Fin 2 → Fin 2 → ℤ := ![![![0, 4], ![0, 6]], ![![1, 4], ![2, 5]]]

lemma two_case : HasConsecutiveLineSums cube2 := by
  refine ⟨by decide, 0, ?_⟩
  have h : Finset.univ.image (lineSum cube2) = Finset.Ico 0 12 := by decide
  have e : Set.range (lineSum cube2) = ↑(Finset.univ.image (lineSum cube2)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [e, h, Finset.coe_Ico]
  norm_num

end OMA.H_mo162476

open OMA.H_mo162476

theorem OMA.solution : type_of% @OMA.S_mo_162476.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · exact ⟨cube2, two_case⟩
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact absurd hp Nat.not_prime_one
      · exact h
    exact odd_case k hk
