import NWCoefficientCatalogue

namespace Pilot

def natRowResidue (p : Nat) (hp : 0 < p) (i : Nat) : Fin p :=
  ⟨i % p, Nat.mod_lt _ hp⟩

theorem boundedRowResiduesInjective (p rows : Nat) (hp : 0 < p) (hrows : rows ≤ p)
    (i j : Nat) (hi : i < rows) (hj : j < rows) :
    natRowResidue p hp i = natRowResidue p hp j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    change i % p = j % p at e
    simpa only [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hrows),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj hrows)] using e
  · rintro rfl
    rfl

theorem fieldRowReduction (p x : Nat) (coeffs : List Nat) :
    evalHornerMod p (x % p) coeffs = evalHornerMod p x coeffs := by
  induction coeffs with
  | nil => rfl
  | cons a cs ih =>
    simp only [evalHornerMod, ih]
    conv => lhs; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod]

theorem boundedRowsUseFieldRoots (p rows : Nat) (a b : List Nat) (hp : 0 < p)
    (hrows : rows ≤ p) (roots : List (Fin p))
    (capture : ∀ i : Fin p, evalHornerMod p i.val a = evalHornerMod p i.val b → i ∈ roots) :
    marked (List.zipWith (· && ·) (gridMask p (fieldColumns p rows a))
                                (gridMask p (fieldColumns p rows b))) ≤ roots.length := by
  apply boundGridOverlapByRootList p rows a b hp (natRowResidue p hp) roots
  · intro i j hi hj
    exact (boundedRowResiduesInjective p rows hp hrows i j hi hj).1
  · intro i hi agree
    apply capture
    change evalHornerMod p (i % p) a = evalHornerMod p (i % p) b
    simpa only [fieldRowReduction] using agree

/-- A prime modulus does not suffice if rows wrap around:
    x and zero agree at both row 0 and row 3 modulo 3. -/
theorem wrappedRowsBreakDegreeOne :
    marked (List.zipWith (· && ·) (gridMask 3 (fieldColumns 3 4 [0,1]))
                                (gridMask 3 (fieldColumns 3 4 [0,0]))) = 2 := by decide

#print axioms boundedRowResiduesInjective
#print axioms boundedRowsUseFieldRoots
#print axioms wrappedRowsBreakDegreeOne
end Pilot
