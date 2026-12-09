import Std.Tactic

namespace PvsNP

/-- If the sum of the two rail populations is three, a common part of
size k leaves an odd, nonzero number of vertices in their symmetric difference. -/
theorem rungDifferencePositive (a b k d : Nat)
    (htotal : a + b = 3) (hdiff : d + 2 * k = a + b) : 1 ≤ d := by
  omega

/-- The arithmetic of the three-vertex cut certificate. The geometric
lower bounds on cycle edges are explicit hypotheses, not proved here. -/
theorem cutAtThree (a b k d left right : Nat)
    (htotal : a + b = 3) (hdiff : d + 2 * k = a + b)
    (hl : 0 < a → 2 ≤ left) (hr : 0 < b → 2 ≤ right)
    (hk : k ≤ a ∧ k ≤ b) : 5 ≤ left + right + d := by
  have hp := rungDifferencePositive a b k d htotal hdiff
  obtain ⟨hka, hkb⟩ := hk
  by_cases ha : a = 0
  · have hb : 0 < b := by omega
    have := hr hb
    omega
  · by_cases hb : b = 0
    · have ha' : 0 < a := by omega
      have := hl ha'
      omega
    · have ha' : 0 < a := by omega
      have hb' : 0 < b := by omega
      have := hl ha'
      have := hr hb'
      omega

/-- A path starting at zero whose count increases by at most one per move
must visit any intermediate count. Decreases are allowed. -/
theorem visits (s : Nat → Nat) (h0 : s 0 = 0)
    (hstep : ∀ i, s (i + 1) ≤ s i + 1) (k n : Nat)
    (hn : k ≤ s n) : ∃ i ≤ n, s i = k := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_refl 0, by omega⟩
  | succ n ih =>
    by_cases h : k ≤ s n
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩
    · have hs := hstep n
      exact ⟨n + 1, Nat.le_refl _, by omega⟩

#print axioms rungDifferencePositive
#print axioms cutAtThree
#print axioms visits
end PvsNP
