import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

theorem OG.S2b9e845f78a61532e7127d66699af970 : ∀ (n : ℕ) (E : Finset (Fin n) → ℤ), E ∅ = 0 → (∀ i, E {i} = 0) → (∀ S : Finset (Fin n), 4 ≤ S.card → (∑ T ∈ S.powerset, (-1 : ℤ)^T.card * E T) = 0) → (∃ S, ¬ (9 : ℤ) ∣ E S) → ∃ S : Finset (Fin n), (S.card = 2 ∨ S.card = 3) ∧ ¬ (9 : ℤ) ∣ E S := by
  intro n E hEmpty hSingle hDegree hBad
  -- Multiplication by a sign cannot create divisibility by nine.
  have removeSign (z : ℤ) (k : ℕ) (hz : (9 : ℤ) ∣ (-1 : ℤ)^k * z) :
      (9 : ℤ) ∣ z := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      apply ih
      rw [pow_succ', neg_one_mul, neg_mul] at hz
      exact dvd_neg.mp hz

  -- If every pair and triple passes, propagate divisibility to all larger sets.
  by_contra noSmall
  obtain ⟨S, hS⟩ := hBad
  apply hS
  refine Finset.strongInductionOn S ?_
  intro U ih
  by_cases h0 : U.card = 0
  · rw [Finset.card_eq_zero.mp h0, hEmpty]
    exact dvd_zero _
  by_cases h1 : U.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [hSingle]
    exact dvd_zero _
  by_cases h23 : U.card = 2 ∨ U.card = 3
  · by_contra hU
    exact noSmall ⟨U, h23, hU⟩

  -- The only term not covered by the induction hypothesis is the top term.
  let term := fun T : Finset (Fin n) => (-1 : ℤ)^T.card * E T
  have proper : (9 : ℤ) ∣ ∑ T ∈ U.powerset.erase U, term T := by
    apply Finset.dvd_sum
    intro T hT
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hT
    have hlt : T ⊂ U := lt_of_le_of_ne (Finset.mem_powerset.mp hsub) hne
    exact dvd_mul_of_dvd_right (ih T hlt) _
  have top : U ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl U)
  have total : (∑ T ∈ U.powerset, term T) = 0 := hDegree U (by omega)
  have cancel := Finset.sum_erase_add U.powerset term top
  rw [total] at cancel
  apply removeSign (E U) U.card
  change (9 : ℤ) ∣ term U
  rw [show term U = -(∑ T ∈ U.powerset.erase U, term T) by omega]
  exact dvd_neg.mpr proper
