import Mathlib.Tactic.LinearCombination

theorem OG.S8abe26b7cc96d8522ef076bb4e41c4c5 : ∀ T D : ℤ, ∀ F : ℕ → ℤ, (∀ n, F (n+2) = T*F (n+1)-D*F n) → ∀ k : ℕ, T*F k = 2*F (k+1) → 2*F (k+3) = T*(T*T-3*D)*F k := by
  intro T D F recF k swap
  -- Cancel F (k+2) first, then use the swap to eliminate 2 * F (k+1).
  linear_combination 2 * recF (k+1) + 2*T * recF k - (T*T-D) * swap
