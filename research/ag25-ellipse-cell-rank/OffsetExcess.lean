import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace DotOffsets
theorem excessBound {n : Nat}
    (cplus cminus aplus aminus target : Fin n → Int)
    (hbalance : ∀ i, cplus i = cminus i)
    (hplus : ∀ i, target i ≤ cplus i + aplus i)
    (hminus : ∀ i, target i ≤ cminus i + aminus i) :
    (∑ i, |aplus i - aminus i|) ≤
      ∑ i, ((cplus i + aplus i - target i) + (cminus i + aminus i - target i)) := by
  apply Finset.sum_le_sum
  intro i _
  rw [abs_le]
  have hp := hplus i
  have hm := hminus i
  have hb := hbalance i
  constructor <;> omega
#print axioms DotOffsets.excessBound
end DotOffsets
