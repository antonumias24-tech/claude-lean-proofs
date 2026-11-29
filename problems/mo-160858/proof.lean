import OMAStatements.S_mo_160858
import Mathlib

open Polynomial

namespace OMA.H_mo160858

section General

variable {R K : Type} [CommRing R] [Field K] (π : R →+* K) (ϖ : R)

/-- Elements in the kernel are multiples of `ϖ`, hence nilpotent. -/
lemma unit_of_ne (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ ∃ y, x = ϖ * y)
    {N : ℕ} (hN : ϖ ^ N = 0) (x : R) (hx : π x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := hπ (π x)⁻¹
  have h0 : π (x * y - 1) = 0 := by simp [hy, hx]
  obtain ⟨z, hz⟩ := (hker _).1 h0
  have hn : IsNilpotent (x * y - 1) := ⟨N, by rw [hz, mul_pow, hN, zero_mul]⟩
  have hu : IsUnit (x * y) := by
    have := hn.isUnit_one_add
    simpa using this
  exact isUnit_of_mul_isUnit_left hu

lemma poly_ker (hker : ∀ x, π x = 0 ↔ ∃ y, x = ϖ * y) (g : R[X]) (hg : g.map π = 0) :
    ∃ e : R[X], g = C ϖ * e := by
  have hk : RingHom.ker π = Ideal.span {ϖ} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, hker]
    constructor
    · rintro ⟨y, rfl⟩; exact dvd_mul_right _ _
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  have : g ∈ RingHom.ker (mapRingHom π) := by
    rw [RingHom.mem_ker]; simpa using hg
  rw [ker_mapRingHom, hk, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨e, he⟩ := this
  exact ⟨e, he⟩

/-- Top-degree Weierstrass decomposition: `g = u * m` with `u` a unit and `m` monic of the degree
of the reduction of `g`. -/
lemma weier [Nontrivial R] (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ ∃ y, x = ϖ * y)
    {N : ℕ} (hN : ϖ ^ N = 0) (g : R[X]) (hg : g.map π ≠ 0) :
    ∃ u m : R[X], IsUnit u ∧ m.Monic ∧ m.natDegree = (g.map π).natDegree ∧ g = u * m := by
  set d := (g.map π).natDegree
  have hnil : IsNilpotent (C ϖ) := ⟨N, by rw [← C_pow, hN, C_0]⟩
  -- base step
  have base : ∃ u m e : R[X], IsUnit u ∧ m.Monic ∧ m.natDegree = d ∧ g = u * m + C ϖ ^ 1 * e := by
    set gb := g.map π
    have hc : gb.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
    set mb := C gb.leadingCoeff⁻¹ * gb
    have hmb : mb.Monic := by
      simp only [mb, Monic, leadingCoeff_mul, leadingCoeff_C]
      exact inv_mul_cancel₀ hc
    have hmbd : mb.natDegree = d := by
      simp only [mb, d]
      rw [natDegree_C_mul (inv_ne_zero hc)]
    have hlift : mb ∈ lifts π := by
      rw [lifts_iff_coeff_lifts]; intro n; exact hπ _
    obtain ⟨m, hm1, hm2, hm3⟩ := lifts_and_natDegree_eq_and_monic hlift hmb
    obtain ⟨c, hc'⟩ := hπ gb.leadingCoeff
    have hcu : IsUnit c := unit_of_ne π ϖ hπ hker hN c (by rw [hc']; exact hc)
    obtain ⟨e, he⟩ := poly_ker π ϖ hker (g - C c * m) (by
      rw [Polynomial.map_sub, Polynomial.map_mul, map_C, hm1, hc']
      simp only [mb, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, gb, sub_self])
    refine ⟨C c, m, e, isUnit_C.mpr hcu, hm3, hm2.trans hmbd, ?_⟩
    rw [pow_one, ← he]; ring
  -- induction
  have step : ∀ k : ℕ, ∃ u m e : R[X], IsUnit u ∧ m.Monic ∧ m.natDegree = d ∧
      g = u * m + C ϖ ^ (k + 1) * e := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      obtain ⟨u, m, e, hu, hm, hmd, hg'⟩ := ih
      obtain ⟨U, rfl⟩ := hu
      set e' := (↑U⁻¹ : R[X]) * e
      have he : e = ↑U * e' := by simp [e', ← mul_assoc]
      set q := e' /ₘ m
      set s := e' %ₘ m
      have hdiv : e' = s + m * q := (modByMonic_add_div e' m).symm
      set P := C ϖ ^ (k + 1)
      have hPn : IsNilpotent (P * q) :=
        (Commute.all _ _).isNilpotent_mul_right (by
          simp only [P, pow_succ]; exact (Commute.all _ _).isNilpotent_mul_left hnil)
      have hdeg : (P * s).degree < m.degree := by
        have h1 : (P * s).degree ≤ s.degree := by
          simp only [P, ← C_pow, ← smul_eq_C_mul]; exact degree_smul_le _ _
        exact lt_of_le_of_lt h1 (degree_modByMonic_lt e' hm)
      refine ⟨↑U * (1 + P * q), m + P * s, -(↑U * C ϖ ^ k * q * s),
        U.isUnit.mul hPn.isUnit_one_add, hm.add_of_left hdeg,
        (natDegree_add_eq_left_of_degree_lt hdeg).trans hmd, ?_⟩
      rw [hg', he, hdiv]
      simp only [P]
      ring
  obtain ⟨u, m, e, hu, hm, hmd, hg'⟩ := step (N - 1)
  refine ⟨u, m, hu, hm, hmd, ?_⟩
  have : C ϖ ^ (N - 1 + 1) = 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : (1 : R) = 0 := by simp at hN
      exact absurd this one_ne_zero
    · rw [Nat.sub_add_cancel h, ← C_pow, hN, C_0]
  rw [hg', this, zero_mul, add_zero]

end General

section Main

lemma zmod_ker (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) x = 0 ↔
      ∃ y, x = (p : ZMod (p ^ r)) * y := by
  constructor
  · intro h
    rw [ZMod.castHom_apply, ← ZMod.natCast_zmod_val x, ZMod.cast_natCast (dvd_pow_self p
      (by omega : r ≠ 0)), ZMod.natCast_eq_zero_iff] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨(t : ZMod (p ^ r)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem main_proof : ∀ (p r : ℕ), p.Prime → 1 ≤ r → ∀ (u v : ℤ),
    ¬ Irreducible (X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r))) →
    ∃ g h : (ZMod (p ^ r))[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r)) = g * h := by
  intro p r hp hr u v hirr
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  set R := ZMod (p ^ r)
  set π := ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)
  have hπ : Function.Surjective π := ZMod.ringHom_surjective π
  have hker := zmod_ker p r hr
  have hN : (p : R) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  set a : R := (u : R)
  set b : R := (v : R)
  set f : R[X] := X ^ 4 + C a * X ^ 2 + C b with hf_def
  have hfm : f.Monic := by simp only [f]; monicity!
  have hfd : f.natDegree = 4 := by simp only [f]; compute_degree!
  have hfu : ¬ IsUnit f := by
    rw [hfm.isUnit_iff]; intro h; rw [h, natDegree_one] at hfd; omega
  obtain ⟨g, h, hgh, hg, hh⟩ : ∃ g h : R[X], f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra hc
    push Not at hc
    apply hirr
    refine ⟨hfu, fun g h e => ?_⟩
    by_contra hc2
    push Not at hc2
    exact hc2.2 (hc g h e hc2.1)
  have hfb : (f.map π).natDegree = 4 := by rw [hfm.natDegree_map, hfd]
  have hfb0 : f.map π ≠ 0 := (hfm.map π).ne_zero
  have hgb0 : g.map π ≠ 0 := by
    intro h0; apply hfb0; rw [hgh, Polynomial.map_mul, h0, zero_mul]
  have hhb0 : h.map π ≠ 0 := by
    intro h0; apply hfb0; rw [hgh, Polynomial.map_mul, h0, mul_zero]
  have hsum : (g.map π).natDegree + (h.map π).natDegree = 4 := by
    rw [← hfb, hgh, Polynomial.map_mul, natDegree_mul hgb0 hhb0]
  obtain ⟨ug, mg, hug, hmg, hmgd, hgeq⟩ := weier π (p : R) hπ hker hN g hgb0
  obtain ⟨uh, mh, huh, hmh, hmhd, hheq⟩ := weier π (p : R) hπ hker hN h hhb0
  have hg1 : 1 ≤ (g.map π).natDegree := by
    by_contra h0
    apply hg
    have : mg.natDegree = 0 := by omega
    rw [hgeq, eq_one_of_monic_natDegree_zero hmg this, mul_one]; exact hug
  have hh1 : 1 ≤ (h.map π).natDegree := by
    by_contra h0
    apply hh
    have : mh.natDegree = 0 := by omega
    rw [hheq, eq_one_of_monic_natDegree_zero hmh this, mul_one]; exact huh
  set w := ug * h
  have hfw : f = mg * w := by rw [hgh, hgeq]; simp only [w]; ring
  have hwm : w.Monic := hmg.of_mul_monic_left (by rw [← hfw]; exact hfm)
  have hwd : mg.natDegree + w.natDegree = 4 := by rw [← hfd, hfw, hmg.natDegree_mul hwm]
  have lin : ∀ ℓ k : R[X], ℓ.Monic → ℓ.natDegree = 1 → f = ℓ * k →
      ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧ f = g * h := by
    intro ℓ k hℓ hℓd hfk
    set c := -ℓ.coeff 0
    have hroot : f.eval c = 0 := by
      rw [hfk, eval_mul, hℓ.eq_X_add_C hℓd]; simp [c]
    have hb : b = -(c ^ 4 + a * c ^ 2) := by
      simp only [f, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hroot
      linear_combination hroot
    refine ⟨X ^ 2 + C (-c ^ 2), X ^ 2 + C (c ^ 2 + a), ?_, ?_, ?_, ?_, ?_⟩
    · monicity!
    · monicity!
    · compute_degree!
    · compute_degree!
    · simp only [f, hb, map_neg, map_add, map_mul, map_pow]; ring
  have hgd : mg.natDegree = (g.map π).natDegree := hmgd
  rcases (by omega : mg.natDegree = 1 ∨ mg.natDegree = 2 ∨ mg.natDegree = 3) with h1 | h2 | h3
  · exact lin mg w hmg h1 hfw
  · exact ⟨mg, w, hmg, hwm, h2, by omega, hfw⟩
  · exact lin w mg hwm (by omega) (by rw [hfw, mul_comm])

end Main

end OMA.H_mo160858

theorem OMA.solution : type_of% @OMA.S_mo_160858.main := OMA.H_mo160858.main_proof
