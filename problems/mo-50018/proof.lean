import OMAStatements.S_mo_50018
import Mathlib

/-!
Proof of MO 50018 (answer: yes). Order the indices `n_H < n_K < n_L`. Counting cosets of the normal core
in a finite quotient, two disjoint `H`-cosets cannot fit in `Ky ∪ Lz`; with `H (Ky ∪ Lz) = Ky ∪ Lz` this
forces `K ≤ H`. Then `Kz` is too large to fit in `Lz`, so it meets `Hx`, and `K ≤ H` gives `z ∈ Hx`,
contradicting `Hx ∩ Lz = ∅`.
-/

namespace OMA.H_mo50018

open Pointwise

variable {G : Type} [Group G]

lemma mem_coset {S : Subgroup G} {g w : G} : w ∈ (S : Set G) * {g} ↔ w * g⁻¹ ∈ S := by
  rw [Set.mul_singleton]
  constructor
  · rintro ⟨s, hs, rfl⟩; simpa using hs
  · intro h; exact ⟨w * g⁻¹, h, by simp⟩

/-- Pointwise form of `S · X = X`. -/
lemma stable_of_eq {S : Subgroup G} {X Y : Set G}
    (h : (S : Set G) * X ∪ (S : Set G) * Y = X ∪ Y) :
    ∀ s ∈ S, ∀ w ∈ X ∪ Y, s * w ∈ X ∪ Y := by
  intro s hs w hw
  rw [← h, ← Set.mul_union]
  exact Set.mul_mem_mul hs hw

lemma swap {S : Subgroup G} {X Y : Set G} (h : ∀ s ∈ S, ∀ w ∈ X ∪ Y, s * w ∈ X ∪ Y) :
    ∀ s ∈ S, ∀ w ∈ Y ∪ X, s * w ∈ Y ∪ X := by
  simpa only [Set.union_comm Y X] using h

lemma key (H K L : Subgroup G) [H.FiniteIndex] [K.FiniteIndex] [L.FiniteIndex] (x y z : G)
    (hac : Disjoint ((H : Set G) * {x}) ((L : Set G) * {z}))
    (hH : ∀ s ∈ H, ∀ w ∈ (K : Set G) * {y} ∪ (L : Set G) * {z},
      s * w ∈ (K : Set G) * {y} ∪ (L : Set G) * {z})
    (hK : ∀ s ∈ K, ∀ w ∈ (H : Set G) * {x} ∪ (L : Set G) * {z},
      s * w ∈ (H : Set G) * {x} ∪ (L : Set G) * {z})
    (h1 : H.index < K.index) (h2 : H.index < L.index) (h3 : K.index < L.index) : False := by
  set N := (H ⊓ K ⊓ L).normalCore with hNdef
  have hNH : N ≤ H := (Subgroup.normalCore_le _).trans (inf_le_left.trans inf_le_left)
  have hNK : N ≤ K := (Subgroup.normalCore_le _).trans (inf_le_left.trans inf_le_right)
  have hNL : N ≤ L := (Subgroup.normalCore_le _).trans inf_le_right
  set π := QuotientGroup.mk' N
  -- counting cosets in the finite group `G ⧸ N`
  have hcount : ∀ (S : Subgroup G), N ≤ S → ∀ g : G,
      (π '' ((S : Set G) * {g})).ncard * S.index = Nat.card (G ⧸ N) := by
    intro S hS g
    rw [Set.image_mul, Set.image_singleton, Set.mul_singleton,
      Set.ncard_image_of_injective _ (mul_left_injective _)]
    have : π '' (S : Set G) = ((S.map π : Subgroup (G ⧸ N)) : Set (G ⧸ N)) := by
      simp [Subgroup.coe_map]
    have hi : (S.map π).index = S.index :=
      Subgroup.index_map_eq (H := S) (f := π) (QuotientGroup.mk'_surjective N)
        (by rw [QuotientGroup.ker_mk']; exact hS)
    rw [this, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, ← hi]
    exact Subgroup.card_mul_index _
  have hQ : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  set cH := (π '' ((H : Set G) * {y})).ncard
  have eH : ∀ g, (π '' ((H : Set G) * {g})).ncard = cH := by
    intro g
    have a := hcount H hNH g; have b := hcount H hNH y
    have hi : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
    exact Nat.eq_of_mul_eq_mul_right hi (a.trans b.symm)
  set cK := (π '' ((K : Set G) * {y})).ncard with hcK
  set cL := (π '' ((L : Set G) * {z})).ncard with hcL
  have eK : ∀ g, (π '' ((K : Set G) * {g})).ncard = cK := by
    intro g
    have hi : 0 < K.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
    exact Nat.eq_of_mul_eq_mul_right hi ((hcount K hNK g).trans (hcount K hNK y).symm)
  have ecH : cH * H.index = Nat.card (G ⧸ N) := hcount H hNH y
  have ecK : cK * K.index = Nat.card (G ⧸ N) := hcount K hNK y
  have ecL : cL * L.index = Nat.card (G ⧸ N) := hcount L hNL z
  have hKH : cK < cH := by
    by_contra hc; push Not at hc
    have : cH * K.index ≤ cK * K.index := Nat.mul_le_mul_right _ hc
    have hcH : 0 < cH := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at ecH; omega)
    nlinarith
  have hLH : cL < cH := by
    by_contra hc; push Not at hc
    have : cH * L.index ≤ cL * L.index := Nat.mul_le_mul_right _ hc
    have hcH : 0 < cH := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at ecH; omega)
    nlinarith
  have hLK : cL < cK := by
    by_contra hc; push Not at hc
    have : cK * L.index ≤ cL * L.index := Nat.mul_le_mul_right _ hc
    have hcK0 : 0 < cK := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at ecK; omega)
    nlinarith
  -- Step 1: `K ≤ H`.
  have hKleH : K ≤ H := by
    intro k hk
    by_contra hkH
    set X := (K : Set G) * {y} ∪ (L : Set G) * {z}
    have hyX : y ∈ X := Or.inl (mem_coset.mpr (by simp))
    have hkyX : k * y ∈ X := Or.inl (mem_coset.mpr (by simpa using hk))
    have sub : ∀ g ∈ X, (H : Set G) * {g} ⊆ X := by
      intro g hg w hw
      have hw' := mem_coset.mp hw
      have := hH _ hw' g hg
      simpa using this
    have hdisj : Disjoint (π '' ((H : Set G) * {y})) (π '' ((H : Set G) * {k * y})) := by
      rw [Set.disjoint_left]
      rintro q ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have ha' := mem_coset.mp ha
      have hb' := mem_coset.mp hb
      have hq : a⁻¹ * b ∈ N := by
        have := (QuotientGroup.eq (s := N)).mp hab.symm
        simpa using this
      have hconj : y * (a⁻¹ * b) * y⁻¹ ∈ N :=
        (Subgroup.normalCore_normal _).conj_mem _ hq y
      have : y * (a⁻¹ * b) * y⁻¹ ∈ H := hNH hconj
      apply hkH
      have e : k = (b * (k * y)⁻¹)⁻¹ * ((a * y⁻¹) * (y * (a⁻¹ * b) * y⁻¹)) := by group
      rw [e]
      exact H.mul_mem (H.inv_mem hb') (H.mul_mem ha' this)
    have hle : (π '' ((H : Set G) * {y}) ∪ π '' ((H : Set G) * {k * y})).ncard ≤ (π '' X).ncard :=
      Set.ncard_le_ncard (Set.union_subset (Set.image_mono (sub y hyX))
        (Set.image_mono (sub _ hkyX))) (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), eH, eH] at hle
    have hX : (π '' X).ncard ≤ cK + cL := by
      rw [Set.image_union]; exact Set.ncard_union_le _ _
    omega
  -- Step 2: the coset `K z` must meet `H x`, which forces `z ∈ H x`.
  have hz : z ∈ (L : Set G) * {z} := mem_coset.mpr (by simp)
  by_cases hsub : (K : Set G) * {z} ⊆ (L : Set G) * {z}
  · have := Set.ncard_le_ncard (Set.image_mono (f := π) hsub) (Set.toFinite _)
    rw [eK] at this
    omega
  · obtain ⟨w, hw, hwL⟩ := Set.not_subset.mp hsub
    have hw' := mem_coset.mp hw
    have hwa : w ∈ (H : Set G) * {x} ∪ (L : Set G) * {z} := by
      have := hK _ hw' z (Or.inr hz)
      simpa using this
    rcases hwa with hwa | hwa
    · have hwx := mem_coset.mp hwa
      have hzx : z ∈ (H : Set G) * {x} := by
        refine mem_coset.mpr ?_
        have e : z * x⁻¹ = (w * z⁻¹)⁻¹ * (w * x⁻¹) := by group
        rw [e]; exact H.mul_mem (H.inv_mem (hKleH hw')) hwx
      exact Set.disjoint_left.mp hac hzx hz
    · exact hwL hwa

end OMA.H_mo50018

open OMA.H_mo50018

theorem OMA.solution : type_of% @OMA.S_mo_50018.main := by
  intro G _ G₁ G₂ G₃ _ _ _ x₁ x₂ x₃ d12 d23 d13 e1 e2 e3
  have s1 := stable_of_eq e1
  have s2 := stable_of_eq e2
  have s3 := stable_of_eq e3
  by_contra hne
  push Not at hne
  obtain ⟨n12, n23, n13⟩ := hne
  rcases lt_or_gt_of_ne n12 with a | a <;> rcases lt_or_gt_of_ne n23 with b | b <;>
    rcases lt_or_gt_of_ne n13 with c | c
  · exact key G₁ G₂ G₃ x₁ x₂ x₃ d13 s1 s2 a c b
  · omega
  · exact key G₁ G₃ G₂ x₁ x₃ x₂ d12 (swap s1) s3 c a b
  · exact key G₃ G₁ G₂ x₃ x₁ x₂ d23.symm s3 (swap s1) c b a
  · exact key G₂ G₁ G₃ x₂ x₁ x₃ d23 s2 s1 a b c
  · exact key G₂ G₃ G₁ x₂ x₃ x₁ d12.symm (swap s2) (swap s3) b a c
  · omega
  · exact key G₃ G₂ G₁ x₃ x₂ x₁ d13.symm (swap s3) (swap s2) b c a
