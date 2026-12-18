import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

namespace TwoEdgeLoss

def wt (a : Bool) : Nat := if a then 1 else 0

theorem sharedCell (a b c : Bool) :
    wt (a && b) + wt (a && c) ≤ wt a + wt b + wt c - 1 := by
  cases a <;> cases b <;> cases c <;> decide

theorem disjointCell (a b c d : Bool) :
    wt (a && b) + wt (c && d) ≤ wt a + wt b + wt c + wt d - 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sharedSum {I : Type} (s : Finset I)
    (a b c : I → Bool) (hits : I → Nat)
    (h : ∀ i ∈ s, wt (a i) + wt (b i) + wt (c i) ≤ hits i) :
    s.sum (fun i => wt (a i && b i)) + s.sum (fun i => wt (a i && c i)) ≤
      s.sum (fun i => hits i - 1) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi =>
    (sharedCell (a i) (b i) (c i)).trans (Nat.sub_le_sub_right (h i hi) 1))

theorem disjointSum {I : Type} (s : Finset I)
    (a b c d : I → Bool) (hits : I → Nat)
    (h : ∀ i ∈ s, wt (a i) + wt (b i) + wt (c i) + wt (d i) ≤ hits i) :
    s.sum (fun i => wt (a i && b i)) + s.sum (fun i => wt (c i && d i)) ≤
      s.sum (fun i => hits i - 1) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi =>
    (disjointCell (a i) (b i) (c i) (d i)).trans (Nat.sub_le_sub_right (h i hi) 1))

#print axioms sharedSum
#print axioms disjointSum

end TwoEdgeLoss
