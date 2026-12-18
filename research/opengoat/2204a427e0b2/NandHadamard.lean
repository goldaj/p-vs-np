import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-- After input scalings, a binary NAND edge has entries `a,b,c,0`.
    In the two Hadamard bases, either pair of zero entries would force
    `2*a = 0`. This checks only this last algebraic step. -/
theorem nand_hadamard_pairs_nonzero
    {K : Type*} [Field K] (a b c : K) (ha : a ≠ 0) (htwo : (2 : K) ≠ 0) :
    ¬ ((a - b + c = 0 ∧ a + b - c = 0) ∨
       (a + b + c = 0 ∧ a - b - c = 0)) := by
  intro h
  have hs : (2 : K) * a = 0 := by
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · calc
        (2 : K) * a = (a - b + c) + (a + b - c) := by ring
        _ = 0 := by simp [hl, hr]
    · calc
        (2 : K) * a = (a + b + c) + (a - b - c) := by ring
        _ = 0 := by simp [hl, hr]
  exact (mul_ne_zero htwo ha) hs

#print axioms nand_hadamard_pairs_nonzero
