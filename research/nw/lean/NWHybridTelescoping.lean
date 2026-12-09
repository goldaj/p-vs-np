/- Discrete hybrid telescope, using integer scores on a common scale. -/
namespace Pilot

theorem hybridBound (f : Nat → Int) (n : Nat) (budget : Int)
    (step : ∀ i < n, f (i + 1) ≤ f i + budget ∧ f i ≤ f (i + 1) + budget) :
    f n ≤ f 0 + (Int.ofNat n) * budget ∧
    f 0 ≤ f n + (Int.ofNat n) * budget := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have endStep := step n (Nat.lt_succ_self n)
    have cast : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [cast, Int.add_mul, Int.one_mul]
    constructor <;> omega

theorem largeGapForcesHybridStep (f : Nat → Int) (n : Nat) (budget : Int)
    (gap : f 0 + (Int.ofNat n) * budget < f n ∨
           f n + (Int.ofNat n) * budget < f 0) :
    ∃ i < n, f i + budget < f (i + 1) ∨ f (i + 1) + budget < f i := by
  classical
  by_cases hex : ∃ i < n, f i + budget < f (i + 1) ∨ f (i + 1) + budget < f i
  · exact hex
  · have b := hybridBound f n budget (by
      intro i hi
      constructor
      · exact Int.le_of_not_gt (fun h => hex ⟨i, hi, Or.inl h⟩)
      · exact Int.le_of_not_gt (fun h => hex ⟨i, hi, Or.inr h⟩))
    exfalso
    rcases gap with h | h
    · exact (Int.not_lt_of_ge b.1) h
    · exact (Int.not_lt_of_ge b.2) h

#print axioms hybridBound
#print axioms largeGapForcesHybridStep
end Pilot
