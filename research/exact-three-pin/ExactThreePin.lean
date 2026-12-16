import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

namespace Eclaire.ExactThreePin

def edgeMask (d : Nat) : Nat := 15 ^^^ (1 <<< d)
def clause (a d : Nat) (x : Fin 16) : Prop :=
  (x.val &&& edgeMask d) ≠ (a &&& edgeMask d)
instance (a d : Nat) (x : Fin 16) : Decidable (clause a d x) :=
  inferInstanceAs (Decidable ((x.val &&& edgeMask d) ≠ (a &&& edgeMask d)))

def pin (x : Fin 16) : Prop :=
  clause 1 1 x ∧ clause 2 0 x ∧ clause 4 0 x ∧ clause 6 3 x ∧
  clause 7 3 x ∧ clause 8 2 x ∧ clause 9 2 x ∧ clause 10 0 x
instance (x : Fin 16) : Decidable (pin x) :=
  inferInstanceAs (Decidable
    (clause 1 1 x ∧ clause 2 0 x ∧ clause 4 0 x ∧ clause 6 3 x ∧
     clause 7 3 x ∧ clause 8 2 x ∧ clause 9 2 x ∧ clause 10 0 x))

theorem pin_iff_zero (x : Fin 16) : pin x ↔ x = 0 := by
  fin_cases x <;> decide

end Eclaire.ExactThreePin
