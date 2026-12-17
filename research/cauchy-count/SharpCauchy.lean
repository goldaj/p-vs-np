import Std

-- Multiply the 2-by-2 rational Cauchy matrix by 12.
-- Row poles 1,2 and column poles 1,2 give [[6,4],[4,3]].
def determinant (a b c d : Int) : Int := a*d-b*c

theorem sharpTwoByTwoIntegerScale :
    determinant 18 12 12 9 ≠ 0 ∧ determinant 18 12 12 8 = 0 ∧ 9 ≠ (8 : Int) := by
  decide
-- Multiplying both matrices by 3 centralizes denominators.
-- The edited bottom-right entry 8/36 is bc/a for the original Cauchy block.

theorem smallRangePairs
    (n r : Nat) (hn : 2 ≤ n) (hr : r ≤ 2)
    (low : r*r ≤ n) (high : n ≤ 2^r) :
    (n=2 ∧ r=1) ∨ (n=4 ∧ r=2) := by
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases with h|h|h
  · subst r
    simp at high
    omega
  · subst r
    simp at high
    omega
  · subst r
    simp at low high
    omega

#print axioms sharpTwoByTwoIntegerScale
#print axioms smallRangePairs
