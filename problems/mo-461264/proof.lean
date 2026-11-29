import OMAStatements.S_mo_461264
import Mathlib

/-!
Solution of MO 461264. If `k² < n`, the map `x ↦ (c₁ x, c₂ x)` into `Fin k × Fin k` is not injective
(pigeonhole). If `n ≤ k²`, write `i = qk + r` with `q < k` and label `c₁ i = r`, `c₂ i = (r + q) mod k`:
both labellings are onto, they give different partitions (compare `0` and `k`), and the pair
`(c₁ i, c₂ i)` determines `i`, so no two points share a block in both.
-/

namespace OMA.H_mo461264

open OMA.S_mo_461264

theorem main_proof : ∀ n k : ℕ, 2 ≤ k → k < n → (OMA.S_mo_461264.Forced n k ↔ k ^ 2 < n) := by
  intro n k hk hkn
  have kpos : 0 < k := by omega
  constructor
  · intro hF
    by_contra hle
    push Not at hle
    let c₁ : Fin n → Fin k := fun i => ⟨i.val % k, Nat.mod_lt _ kpos⟩
    let c₂ : Fin n → Fin k := fun i => ⟨(i.val % k + i.val / k) % k, Nat.mod_lt _ kpos⟩
    have s₁ : Function.Surjective c₁ := by
      intro j
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      ext; simp [c₁, Nat.mod_eq_of_lt j.isLt]
    have s₂ : Function.Surjective c₂ := by
      intro j
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      ext; simp [c₂, Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt j.isLt]
    have hne : ¬ ∀ x y, (c₁ x = c₁ y ↔ c₂ x = c₂ y) := by
      intro h
      have h1 := (h ⟨0, by omega⟩ ⟨k, hkn⟩).mp (by ext; simp [c₁])
      have h2 := congrArg Fin.val h1
      simp only [c₂, Nat.zero_mod, Nat.zero_div, Nat.mod_self, Nat.div_self kpos, zero_add] at h2
      rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at h2
      omega
    obtain ⟨x, y, hxy, e₁, e₂⟩ := hF c₁ c₂ s₁ s₂ hne
    apply hxy
    have r : x.val % k = y.val % k := congrArg Fin.val e₁
    have q : (x.val % k + x.val / k) % k = (y.val % k + y.val / k) % k := congrArg Fin.val e₂
    rw [r] at q
    have qm : x.val / k % k = y.val / k % k := Nat.ModEq.add_left_cancel' _ q
    have hx : x.val / k < k := by
      rw [Nat.div_lt_iff_lt_mul kpos]; have := x.isLt; nlinarith
    have hy : y.val / k < k := by
      rw [Nat.div_lt_iff_lt_mul kpos]; have := y.isLt; nlinarith
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at qm
    ext
    rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, qm, r]
  · intro hlt c₁ c₂ _ _ _
    have hc : Fintype.card (Fin k × Fin k) < Fintype.card (Fin n) := by
      simp [Fintype.card_prod]; nlinarith
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (c₁ i, c₂ i)) hc
    exact ⟨x, y, hxy, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

end OMA.H_mo461264

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := OMA.H_mo461264.main_proof
