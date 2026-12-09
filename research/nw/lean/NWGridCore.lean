/- Coordinate and size layer for an algebraic weak-overlap design.
   This does not assume or prove any generator security theorem. -/
namespace Pilot

def gridSlot (q i y : Nat) : Nat := i * q + y

theorem slotLtRectangle {q i y rows : Nat} (hi : i < rows) (hy : y < q) :
    gridSlot q i y < rows * q := by
  have h : i * q + y < (i + 1) * q := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hy _
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right q hi)

theorem slotEqIff {q i j y z : Nat} (hy : y < q) (hz : z < q) :
    gridSlot q i y = gridSlot q j z ↔ i = j ∧ y = z := by
  constructor
  · intro h
    have reduce (k v : Nat) (hv : v < q) : gridSlot q k v % q = v := by
      unfold gridSlot
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv]
    have hmod := congrArg (· % q) h
    rw [reduce i y hy, reduce j z hz] at hmod
    have hp : 0 < q := Nat.zero_lt_of_lt hy
    refine ⟨?_, hmod⟩
    unfold gridSlot at h
    rw [← hmod] at h
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel h)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem sameRowOverlap (q : Nat) (f g : Nat → Nat) (rows : List Nat)
    (bound : ∀ i ∈ rows, f i < q ∧ g i < q) :
    rows.countP (fun i => gridSlot q i (f i) == gridSlot q i (g i)) =
      rows.countP (fun i => f i == g i) := by
  apply List.countP_congr
  intro i hi
  simp only [beq_iff_eq]
  have h := bound i hi
  exact ⟨fun hslot => ((slotEqIff h.1 h.2).1 hslot).2,
    fun he => (slotEqIff h.1 h.2).2 ⟨rfl, he⟩⟩

theorem rectangleFitsQuadratic {m ell q C : Nat}
    (hEll : ell ≤ C * m) (hQ : q ≤ 2 * ell) :
    ell * q ≤ (2 * C * C) * (m * m) := by
  calc
    ell * q ≤ (C * m) * (2 * (C * m)) :=
      Nat.mul_le_mul hEll (Nat.le_trans hQ (Nat.mul_le_mul_left 2 hEll))
    _ = (2 * C * C) * (m * m) := by ac_rfl

#print axioms slotLtRectangle
#print axioms slotEqIff
#print axioms sameRowOverlap
#print axioms rectangleFitsQuadratic
end Pilot
