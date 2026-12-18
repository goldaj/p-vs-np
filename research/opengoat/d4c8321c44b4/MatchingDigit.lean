import Mathlib.Data.ZMod.Basic

namespace MatchingDigit
theorem residue_patterns :
    ∀ a b c : ZMod 3, a + b + c = 0 →
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) ∨
    (a = 2 ∧ b = 2 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
    (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) := by
  decide +kernel

theorem digits :
    ∀ a : Fin 9, ∃ d : Fin 3, a.val = a.val % 3 + 3*d.val := by
  decide +kernel

def A : List Int := [8,4,4,2,4,8,2,4,4,2,8,4,2,4,4,8]
def B : List Int := [2,-2,-2,-4,-2,-4,-4,-8,-2,-4,-4,-8,-4,-8,-8,-16]
def goal (x : Fin 16) : Int :=
  if (x.val.testBit 0 && x.val.testBit 2) != (x.val.testBit 1 && x.val.testBit 3) then -1 else 1

theorem first_digit_collision :
    ∀ x : Fin 16, ((A[x.val]! + 8 * B[x.val]! : Int) : ZMod 9) = (24 * goal x : Int) := by
  decide +kernel

theorem collision_not_exact : A[1]! + 8*B[1]! ≠ 24 * goal ⟨1,by decide⟩ := by
  decide +kernel

#print axioms residue_patterns
#print axioms digits
#print axioms first_digit_collision
#print axioms collision_not_exact
end MatchingDigit
