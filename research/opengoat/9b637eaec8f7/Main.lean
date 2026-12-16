import Mathlib.Data.Nat.Notation

theorem OG.S6e44892d7537b840b5f806f6a70c12b2 : ∀ (n : ℕ) (r : Fin n) (S : Fin n → Prop) (E : Fin n → Fin n → Prop) (p : Fin n → Fin n) (D : Fin n → ℕ), S r → (∀ x, S x → x ≠ r → E x (p x) ∧ S (p x) ∧ D (p x) + 1 ≤ D x) → ∀ U : Fin n → Prop, ¬ U r → (∃ x, S x ∧ U x) → ∃ x, S x ∧ U x ∧ ¬ U (p x) := by
  intro n r S E p D _rootSelected step U rootOutside start
  -- Follow parents while the current vertex is in the region.
  have descend (k : Nat) (x : Fin n) (hx : S x) (ux : U x) (bound : D x ≤ k) :
      ∃ y, S y ∧ U y ∧ ¬ U (p y) := by
    induction k using Nat.strongRecOn generalizing x with
    | ind k ih =>
      have nonroot : x ≠ r := fun eq => rootOutside (eq ▸ ux)
      obtain ⟨_, hp, smaller⟩ := step x hx nonroot
      by_cases inside : U (p x)
      · exact ih (D (p x)) (by omega) (p x) hp inside (Nat.le_refl _)
      · exact ⟨x, hx, ux, inside⟩
  obtain ⟨x, hx, ux⟩ := start
  exact descend (D x) x hx ux (Nat.le_refl _)
