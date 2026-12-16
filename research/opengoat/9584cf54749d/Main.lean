import Mathlib.Data.Int.Basic

theorem OG.S975c4d9fbaa07940bdc09b4e8cd31ca2 : ∀ u v d e : ℤ, 1 ≤ u → 1 ≤ u + d → u * v = 4 → (u + d) * (v + e) = 8 → ¬ (3 : ℤ) ∣ d → e ≠ 0 → (e = -3 ∧ u = 1) ∨ (e = 6 ∧ u = 2) ∨ (e = 3 ∧ u = 4) := by
  intro u v d e hu hu' huv huv' hd he
  -- A positive integer first factor cannot exceed a positive product.
  have bound (a b m : ℤ) (ha : 1 ≤ a) (hm : 0 < m) (hp : a * b = m) : a ≤ m := by
    have ha0 : 0 ≤ a := by omega
    have hb : 1 ≤ b := by
      by_contra h
      have hle := Int.mul_le_mul_of_nonneg_left (show b ≤ 0 by omega) ha0
      rw [Int.mul_zero] at hle
      omega
    have hle := Int.mul_le_mul_of_nonneg_left hb ha0
    rw [Int.mul_one, hp] at hle
    exact hle

  have four (a b : ℤ) (ha : 1 ≤ a) (hp : a * b = 4) :
      (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by
    have hmax := bound a b 4 ha (by decide) hp
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have eight (a b : ℤ) (ha : 1 ≤ a) (hp : a * b = 8) :
      (a = 1 ∧ b = 8) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 8 ∧ b = 1) := by
    have hmax := bound a b 8 ha (by decide) hp
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
        a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

  -- The product lists are independent. Only the two difference tests couple them.
  have old := four u v hu huv
  have new := eight (u+d) (v+e) hu' huv'
  omega
