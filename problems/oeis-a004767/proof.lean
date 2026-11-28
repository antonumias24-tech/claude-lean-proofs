import OMAStatements.S_oeis_a004767

-- Problem: A004767: a(n) = 4*n + 3.
-- Upstream: formal-conjectures statements/oeis-a004767.lean:0 (declaration OMA.S_oeis_a004767.main)
-- Credit: @antonumias24-tech (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea: write the odd number m as 2t+1. Then (3m+1)/2 = 3t+2, which is always larger than m,
-- and 3t+2 is odd exactly when t is odd, i.e. when m leaves remainder 3 mod 4.
-- After turning Odd into remainder conditions, omega settles both directions.

theorem OMA.solution : type_of% @OMA.S_oeis_a004767.main := by
  intro m hm
  rw [Nat.odd_iff] at hm
  simp only [Nat.odd_iff, OMA.S_oeis_a004767.a]
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨m / 4, by omega⟩
  · rintro ⟨n, rfl⟩
    omega
