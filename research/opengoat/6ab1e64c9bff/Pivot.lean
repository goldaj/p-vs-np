import Init

/-!
Each input slot has deletion time 0 (the pivot), 1..t (pure
losses), or > t (outside the prefix). Mark a sign missing at each
positive deletion time up to t. If a marked slot occurs in a clause,
some earlier deletion must already have removed the clause.
-/

namespace Pivot

structure Slot where
  time : Nat
  marked : Prop

def Supply (t : Nat) (a : Slot) : Prop :=
  a.time ≤ t ∧ ¬ a.marked

def Earlier (a b c : Slot) : Prop :=
  a.marked → b.time < a.time ∨ c.time < a.time

/-- A marked occurrence in a triple forces a supply in that triple. -/
theorem supply_of_mark (t : Nat) (a b c : Slot)
    (ma : a.marked) (ha : a.time ≤ t)
    (ea : Earlier a b c) (eb : Earlier b c a) (ec : Earlier c a b) :
    Supply t b ∨ Supply t c := by
  rcases ea ma with h | h
  · by_cases hb : b.time ≤ c.time
    · left
      exact ⟨by omega, fun m => by have := eb m; omega⟩
    · right
      exact ⟨by omega, fun m => by have := ec m; omega⟩
  · by_cases hc : c.time ≤ b.time
    · right
      exact ⟨by omega, fun m => by have := ec m; omega⟩
    · left
      exact ⟨by omega, fun m => by have := eb m; omega⟩

/-- Once the pivot literal is false, its binary persists until the
first endpoint leaves. A missing sign in this binary would require the
other endpoint to have left earlier. -/
theorem binary_collision (t : Nat) (pivot b c : Slot)
    (seed : pivot.time = 0) (unmarked : ¬ pivot.marked)
    (drop : b.time ≤ t ∨ c.time ≤ t)
    (pb : b.marked → c.time < b.time)
    (pc : c.marked → b.time < c.time) :
    Supply t pivot ∧ (Supply t b ∨ Supply t c) := by
  refine ⟨⟨by omega, unmarked⟩, ?_⟩
  by_cases hb : b.time ≤ c.time
  · exact Or.inl ⟨by omega, fun m => by have := pb m; omega⟩
  · exact Or.inr ⟨by omega, fun m => by have := pc m; omega⟩

/-- If at least one retained clause uses the pivot, then r surviving
variables needing both signs require strictly more than 2r raw slots. -/
theorem component_count (r triples incident live : Nat)
    (touches : 1 ≤ incident) (mixed : 2*r ≤ live)
    (capacity : live + incident ≤ 3*triples) :
    2*r + 1 ≤ 3*triples := by omega

end Pivot
