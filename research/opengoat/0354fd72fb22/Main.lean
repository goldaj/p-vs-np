import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

theorem OG.Sca5cb5c16791669ab55cacbc5236d8b6 : let M := Fin 3 → Fin 3 → ℤ; let s := fun (D P : M) ↦ ∑ i, ∑ j, D i j * P i j; ∀ (B G : Set M) (C D : M) (a b : ℕ → ℤ) (k : ℤ), (∀ P ∈ B, s C P = 0 ∧ s D P = 0) → (∀ P ∈ G, s C P = 0 → s D P ≠ 0) → (∀ P ∈ G, s C P ≠ 0 → ∃ i, (s D P * a i)^2 = (s C P * b i)^2) → (∀ i, (k * a i)^2 ≠ (b i)^2) → ∃ E : M, (∀ P ∈ B, s E P = 0) ∧ ∀ P ∈ G, s E P ≠ 0 := by
  intro M s B G C D a b k hB hzero hratio hgap
  let E : M := fun i j => k * C i j + D i j
  have linear (P : M) : s E P = k * s C P + s D P := by
    simp only [s, E, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨E, ?_, ?_⟩
  · intro P hP
    obtain ⟨hc, hd⟩ := hB P hP
    rw [linear, hc, hd, mul_zero, zero_add]
  · intro P hP
    rw [linear]
    by_cases hc : s C P = 0
    · rw [hc, mul_zero, zero_add]
      exact hzero P hP hc
    -- Cancellation at a nonzero old score would realize the omitted square.
    intro he
    obtain ⟨i, hi⟩ := hratio P hP hc
    have hd : s D P = -(k * s C P) := by
      calc
        s D P = k * s C P + s D P - k * s C P := by ring
        _ = _ := by rw [he, zero_sub]
    apply hgap i
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    calc
      (s C P)^2 * (k * a i)^2 = (s D P * a i)^2 := by rw [hd]; ring
      _ = (s C P * b i)^2 := hi
      _ = (s C P)^2 * (b i)^2 := mul_pow _ _ _
