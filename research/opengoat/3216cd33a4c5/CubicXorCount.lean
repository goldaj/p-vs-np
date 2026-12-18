import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
namespace CubicXorCount
def i (b : Bool) : Int := if b then 1 else 0
theorem indicator (a b c : Bool) :
    i (Bool.xor (Bool.xor a b) c) =
    i a + i b + i c - 2 * (i (a && b) + i (a && c) + i (b && c)) + 4 * i (a && b && c) := by
  cases a <;> cases b <;> cases c <;> decide
def countI {X : Type*} (s : Finset X) (p : X → Bool) : Int :=
  ∑ x ∈ s, i (p x)
theorem countI_card {X : Type*} (s : Finset X) (p : X → Bool) :
    countI s p = (s.filter fun x => p x).card := by
  unfold countI i
  rw [← Finset.sum_filter]
  simp
theorem exact_count {X : Type*} (s : Finset X) (p q r : X → Bool) :
    countI s (fun x => Bool.xor (Bool.xor (p x) (q x)) (r x)) =
     countI s p + countI s q + countI s r -
      2 * (countI s (fun x => p x && q x) +
        countI s (fun x => p x && r x) + countI s (fun x => q x && r x)) +
     4 * countI s (fun x => p x && q x && r x) := by
  unfold countI
  simp_rw [indicator]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
#print axioms countI_card
#print axioms exact_count
end CubicXorCount

