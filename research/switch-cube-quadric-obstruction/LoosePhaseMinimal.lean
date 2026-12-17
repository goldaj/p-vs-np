import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.GroupWithZero.Basic
import Lean.Elab.Tactic.Omega

namespace LoosePhase

theorem consecutive_pair_nonneg (x a : Int) :
    0 ≤ (x-a) * (x-(a+1)) := by
  by_cases h : x ≤ a
  · have h₁ : x-a ≤ 0 := by omega
    have h₂ : x-(a+1) ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h₁ h₂
  · have h₁ : 0 ≤ x-a := by omega
    have h₂ : 0 ≤ x-(a+1) := by omega
    exact mul_nonneg h₁ h₂

theorem consecutive_pair_zero (x a : Int) :
    (x-a) * (x-(a+1)) = 0 ↔ x=a ∨ x=a+1 := by
  rw [mul_eq_zero]
  omega

end LoosePhase

#print axioms LoosePhase.consecutive_pair_nonneg
#print axioms LoosePhase.consecutive_pair_zero
