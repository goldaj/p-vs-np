import Lean

namespace CoordinateKernel

def delta : Nat → Nat → Bool
  | 0, w => decide (w % 3 = 0)
  | t+1, w => delta t w ^^ delta t (w+1)

private theorem base (w : Nat) :
    (decide (w % 3 = 0) ^^ decide ((w+1)%3 = 0)) =
      decide ((w+2)%3 ≠ 0) := by
  by_cases h0 : w % 3 = 0
  · have h1 : (w+1)%3 ≠ 0 := by omega
    have h2 : (w+2)%3 ≠ 0 := by omega
    simp [h0,h1,h2]
  · by_cases h1 : (w+1)%3 = 0
    · have h2 : (w+2)%3 ≠ 0 := by omega
      simp [h0,h1,h2]
    · have h2 : (w+2)%3 = 0 := by omega
      simp [h0,h1,h2]

private theorem step (z : Nat) :
    (decide (z%3 ≠ 0) ^^ decide ((z+1)%3 ≠ 0)) =
      decide ((z+2)%3 ≠ 0) := by
  by_cases h0 : z % 3 = 0
  · have h1 : (z+1)%3 ≠ 0 := by omega
    have h2 : (z+2)%3 ≠ 0 := by omega
    simp [h0,h1,h2]
  · by_cases h1 : (z+1)%3 = 0
    · have h2 : (z+2)%3 ≠ 0 := by omega
      simp [h0,h1,h2]
    · have h2 : (z+2)%3 = 0 := by omega
      simp [h0,h1,h2]

theorem mod3_mixed_derivative (k w : Nat) :
    delta (k+1) w = decide ((w+2*(k+1))%3 ≠ 0) := by
  induction k generalizing w with
  | zero => simpa [delta] using base w
  | succ k ih =>
      change (delta (k+1) w ^^ delta (k+1) (w+1)) = _
      rw [ih w, ih (w+1)]
      have h1 : w+1+2*(k+1) = (w+2*(k+1))+1 := by omega
      have h2 : w+2*(k+1+1) = (w+2*(k+1))+2 := by omega
      simpa only [h1,h2] using step (w+2*(k+1))

#print axioms mod3_mixed_derivative
end CoordinateKernel
