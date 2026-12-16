import Mathlib.Data.Nat.Notation

theorem OG.S9a3cb1e91a7725e8fd6eb653907bfcc2 : ∀ (m : ℕ) (a b : ℕ → ℕ) (W R : ℕ → Prop), (∀ t, t + 1 ≤ m → W t → b t = t) → (∀ i, i + 1 ≤ m → R i → ∃ j, b i = j ∧ j + 1 ≤ i ∧ W j ∧ a j = a i ∧ ∀ k, j + 1 ≤ k → k + 1 ≤ i → W k → a k ≠ a i) → ∀ i, i + 1 ≤ m → R i → ∀ j, j + 1 ≤ i → W j → (b j = b i ↔ (j + 1 ≤ i ∧ W j ∧ a j = a i ∧ ∀ k, j + 1 ≤ k → k + 1 ≤ i → W k → a k ≠ a i)) := by
  intro m a b W R names reads i hi ri j hj wj
  obtain ⟨u, hu, hlt, wu, same, last⟩ := reads i hi ri
  -- In the renamed array the two slots are exactly j and u.
  rw [names j (Nat.le_trans hj (Nat.le_of_lt hi)) wj, hu]
  constructor
  · intro h
    subst j
    exact ⟨hlt, wu, same, last⟩
  · rintro ⟨_, _, eqj, lastj⟩
    -- Either strict ordering puts a matching store after a last writer.
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun h => last j h hj wj eqj)
      (Nat.le_of_not_gt fun h => lastj u h hlt wu same)
