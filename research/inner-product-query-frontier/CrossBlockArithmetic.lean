/- Arithmetic only; the stochastic decision-tree model and policy enumeration are in CROSS_BLOCK_ADAPTIVITY.md. -/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem switching_defect (p n : ℚ) : p - max (p - n) 0 = min p n := by
  rcases le_total p n with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    linarith

theorem cross_block_threshold_interval (l : ℚ)
    (lo : 3/16 < l) (hi : l < 5/24) :
    let a : ℚ := 27/32 - 3*l/2
    17/32 < a ∧ 23/32-l < a ∧ 3/4-3*l/2 < a ∧
      9/16-l < a ∧ 15/16-2*l < a ∧ 1-5*l/2 < a := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem cross_block_fixture_gap :
    (27/32 : ℚ) - 3*(13/64)/2 - 17/32 = 1/128 := by
  norm_num

#print axioms switching_defect
#print axioms cross_block_threshold_interval
#print axioms cross_block_fixture_gap
