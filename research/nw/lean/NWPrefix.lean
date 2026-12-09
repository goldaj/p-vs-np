/- Exact count identity when an NW generator ignores trailing seed bits. -/
namespace Pilot

def extendTail (b : Bool) (x : List Bool) := x ++ [b]

def tailLift : Nat → List (List Bool) → List (List Bool)
  | 0, xs => xs
  | k + 1, xs =>
    let ys := tailLift k xs
    ys.map (extendTail false) ++ ys.map (extendTail true)

theorem tailLiftLengthLowerBound (D k : Nat) (xs : List (List Bool))
    (h : ∀ x ∈ xs, D ≤ x.length) :
    ∀ x ∈ tailLift k xs, D ≤ x.length := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    change x ∈ (tailLift k xs).map (extendTail false) ++
      (tailLift k xs).map (extendTail true) at hx
    rcases List.mem_append.mp hx with hx | hx <;>
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩ <;>
      simpa [extendTail] using Nat.le_succ_of_le (ih y hy)

theorem countAfterTailLift (D k : Nat) (xs : List (List Bool))
    (h : ∀ x ∈ xs, D ≤ x.length) (p : List Bool → Bool) :
    (tailLift k xs).countP (fun x => p (x.take D)) =
      xs.countP (fun x => p (x.take D)) * 2 ^ k := by
  induction k with
  | zero => simp [tailLift]
  | succ k ih =>
    let ys := tailLift k xs
    have same (b : Bool) :
        (ys.map (extendTail b)).countP (fun x => p (x.take D)) =
        ys.countP (fun x => p (x.take D)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro x hx
      simp only [Function.comp_apply, extendTail,
        List.take_append_of_le_length (tailLiftLengthLowerBound D k xs h x hx)]
    change (ys.map (extendTail false) ++ ys.map (extendTail true)).countP
      (fun x => p (x.take D)) = _
    rw [List.countP_append, same false, same true]
    change (tailLift k xs).countP (fun x => p (x.take D)) +
      (tailLift k xs).countP (fun x => p (x.take D)) = _
    rw [ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

theorem exactDiscrepancyLift {N T cUniform cGenerated k : Nat}
    (hBelow : 8 * (cUniform * T) ≤ 8 * (cGenerated * N) + N * T)
    (hAbove : 8 * (cGenerated * N) ≤ 8 * (cUniform * T) + N * T) :
    (8 * (cUniform * (T * 2 ^ k)) ≤
       8 * ((cGenerated * 2 ^ k) * N) + N * (T * 2 ^ k)) ∧
    (8 * ((cGenerated * 2 ^ k) * N) ≤
       8 * (cUniform * (T * 2 ^ k)) + N * (T * 2 ^ k)) := by
  have regroup (a b : Nat) :
      8 * ((a * 2 ^ k) * b) = (8 * (a * b)) * 2 ^ k := by ac_rfl
  rw [regroup cGenerated N, ← Nat.mul_assoc cUniform T,
    ← Nat.mul_assoc 8 (cUniform * T), ← Nat.mul_assoc N T]
  constructor
  · simpa only [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ k) hBelow
  · simpa only [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ k) hAbove

#print axioms tailLiftLengthLowerBound
#print axioms countAfterTailLift
#print axioms exactDiscrepancyLift
end Pilot
