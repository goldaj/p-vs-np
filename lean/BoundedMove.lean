import Std.Tactic

namespace PvsNP
namespace BoundedMove

/-- A path may backtrack, but bounded upward jumps cannot skip this interval. -/
theorem firstBand (size : Nat → Nat) (m k n : Nat)
    (hstart : size 0 < m) (hend : m ≤ size n)
    (hstep : ∀ i, size (i + 1) ≤ size i + k) :
    ∃ i ≤ n, m ≤ size i ∧ size i < m + k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m ≤ size n
    · obtain ⟨i, hi, hlow, hhigh⟩ := ih h
      exact ⟨i, by omega, hlow, hhigh⟩
    · have hjump := hstep n
      exact ⟨n+1, Nat.le_refl _, hend, by omega⟩

/-- If every state in the band incurs a stated defect cost, so does some
visited state. This isolates the path argument from the proof of expansion. -/
theorem incursBandCost (size defect : Nat → Nat) (m k n lower : Nat)
    (hstart : size 0 < m) (hend : m ≤ size n)
    (hstep : ∀ i, size (i + 1) ≤ size i + k)
    (hband : ∀ i, m ≤ size i → size i < m + k → lower ≤ defect i) :
    ∃ i ≤ n, lower ≤ defect i := by
  obtain ⟨i, hi, hl, hh⟩ := firstBand size m k n hstart hend hstep
  exact ⟨i, hi, hband i hl hh⟩

/-- The arithmetic crossing needed for size-preserving row exchanges:
each state update may change two bits, not one. -/
theorem hitsTwoOrThree (size : Nat → Nat) (n : Nat)
    (hstart : size 0 = 0) (hend : 2 ≤ size n)
    (hstep : ∀ i, size (i + 1) ≤ size i + 2) :
    ∃ i ≤ n, size i = 2 ∨ size i = 3 := by
  obtain ⟨i, hi, hl, hh⟩ := firstBand size 2 2 n (by omega) hend hstep
  exact ⟨i, hi, by omega⟩

#print axioms firstBand
#print axioms incursBandCost
#print axioms hitsTwoOrThree
end BoundedMove
end PvsNP
