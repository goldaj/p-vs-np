import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OG.Sf87dd1409d264ed6f49092998e987afa : ∀ (h : ℕ) (x : ℝ) (a : ℕ → ℝ), 0 < x → x < 1 → 1+x^(h+2) = x+x^2 →  (∀ i j, i ≤ j → j ≤ h+1 → a i ≤ a j) → ((a (h+1) + x*a (h) - ∑ j ∈ Finset.range (h+1), x^(j+1)*a (j)) = 0 ↔ ∀ i, i ≤ h+1 → a i = a 0) := by
  intro h x a hx hx1 hroot hmono
  -- The characteristic equation makes the total weight exactly 1 + x.
  have telescoping (n : ℕ) :
      (∑ j ∈ Finset.range n, x^(j+1)) * (1-x) = x - x^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ x (n+1)]
      ring
  have mass : (∑ j ∈ Finset.range (h+1), x^(j+1)) = 1+x := by
    apply mul_right_cancel₀ (sub_pos.mpr hx1).ne'
    rw [telescoping]
    linarith only [hroot]

  -- Write the projection as a last increment plus nonnegative gaps.
  have gaps :
      a (h+1) + x * a h - ∑ j ∈ Finset.range (h+1), x^(j+1) * a j =
      a (h+1) - a h + ∑ j ∈ Finset.range (h+1), x^(j+1) * (a h - a j) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
    ring
  rw [gaps]
  constructor
  · intro hzero
    have nonneg : ∀ j ∈ Finset.range (h+1), 0 ≤ x^(j+1) * (a h - a j) := by
      intro j hj
      exact mul_nonneg (pow_nonneg hx.le _) (sub_nonneg.mpr
        (hmono j h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (Nat.le_succ h)))
    have last := hmono h (h+1) (Nat.le_succ h) le_rfl
    have flat : a (h+1) = a h := by
      linarith only [hzero, last, Finset.sum_nonneg nonneg]
    -- Only the gap at index zero is needed to force both endpoints equal.
    have first : x * (a h - a 0) ≤
        ∑ j ∈ Finset.range (h+1), x^(j+1) * (a h - a j) := by
      simpa only [zero_add, pow_one] using
        Finset.single_le_sum nonneg (Finset.mem_range.mpr (Nat.succ_pos h))
    have top : a h ≤ a 0 := by
      apply le_of_not_gt
      intro hlt
      linarith only [hzero, flat, first, mul_pos hx (sub_pos.mpr hlt)]
    intro i hi
    exact le_antisymm ((hmono i (h+1) hi le_rfl).trans (flat.le.trans top))
      (hmono 0 i (Nat.zero_le i) hi)
  · intro hc
    rw [hc (h+1) le_rfl, hc h (Nat.le_succ h), sub_self, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hc j (Finset.mem_range.mp hj).le, sub_self, mul_zero]
