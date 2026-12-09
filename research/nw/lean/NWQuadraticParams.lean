/- Arithmetic for the explicit C3 parameter choice. Bertrand's postulate
   is not axiomatized here; the bound is conditional on the interval. -/
namespace Pilot

def seedMultiplier (e a : Nat) : Nat := 8 * (e + a + 2) * (e + a + 2)

def primeBase (e a m : Nat) : Nat := max (e * (m + 1)) (m + a + 2)

theorem primeBasePositive (e a m : Nat) : 0 < primeBase e a m := by
  unfold primeBase
  have h := Nat.le_max_right (e * (m + 1)) (m + a + 2)
  omega

theorem primeBaseLinear (e a m : Nat) :
    primeBase e a m ≤ (e + a + 2) * (m + 1) := by
  unfold primeBase
  apply Nat.max_le.mpr
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  · have mBound : m ≤ (e + a + 2) * m := by
      simpa using Nat.mul_le_mul_right m (show 1 ≤ e + a + 2 by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem successorSquareBound (m : Nat) :
    (m + 1) * (m + 1) ≤ 2 * (m * m + 1) := by
  have cross : m + m ≤ m * m + 1 := by
    by_cases h : 2 ≤ m
    · have hmul := Nat.mul_le_mul_right m h
      rw [Nat.two_mul] at hmul
      omega
    · have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> decide
  rw [Nat.add_mul, Nat.mul_add m, Nat.mul_one, Nat.one_mul, Nat.two_mul]
  omega

theorem primeSquareFitsExactSeed (e a m p : Nat)
    (hp : p ≤ 2 * primeBase e a m) :
    p * p ≤ seedMultiplier e a * (m * m + 1) := by
  let c := e + a + 2
  have upper : p ≤ 2 * c * (m + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans hp (Nat.mul_le_mul_left 2 (primeBaseLinear e a m))
  calc
    p * p ≤ (2 * c * (m + 1)) * (2 * c * (m + 1)) :=
      Nat.mul_le_mul upper upper
    _ = (4 * c * c) * ((m + 1) * (m + 1)) := by
      change ((2 * c * (m + 1)) * (2 * c * (m + 1))) =
        (2 * 2 * c * c) * ((m + 1) * (m + 1))
      ac_rfl
    _ ≤ (4 * c * c) * (2 * (m * m + 1)) :=
      Nat.mul_le_mul_left _ (successorSquareBound m)
    _ = seedMultiplier e a * (m * m + 1) := by
      change (4 * c * c) * (2 * (m * m + 1)) =
        (4 * 2 * c * c) * (m * m + 1)
      ac_rfl

#print axioms primeBasePositive
#print axioms successorSquareBound
#print axioms primeSquareFitsExactSeed

theorem outputFitsPolynomialCatalogue (p a m : Nat) (hp : m + a + 2 < p) :
    (m * m) ^ a + a ≤ p ^ (2 * a + 1) := by
  let B := (m * m) ^ a
  have pm : m ≤ p := by omega
  have pa : a + 1 ≤ p := by omega
  have ppos : 0 < p := by omega
  have Bbound : B ≤ p ^ (2*a) := by
    change (m * m) ^ a ≤ p ^ (2 * a)
    rw [Nat.pow_mul, Nat.pow_two]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul pm pm) a
  rw [Nat.pow_succ]
  change B + a ≤ p ^ (2 * a) * p
  by_cases hb : 0 < B
  · have oneLe : 1 ≤ B := hb
    have mul := Nat.mul_le_mul Bbound pa
    have apr := Nat.mul_le_mul_right a oneLe
    rw [Nat.one_mul] at apr
    rw [Nat.mul_add, Nat.mul_one] at mul
    omega
  · have z : B = 0 := by omega
    have op : 1 ≤ p ^ (2 * a) := Nat.pow_pos ppos
    have h := Nat.mul_le_mul_right p op
    rw [Nat.one_mul] at h
    omega

#print axioms outputFitsPolynomialCatalogue

/- This budget is deliberately conservative: two copies of D, shared
   lookups with <= 5·2^(2a) gates each, and a fixed terminal allowance.
   No parameter of the encoded arity occurs in it. -/
def witnessCircuitCap (a slots pc : Nat) : Nat :=
  2 * pc + (8 + 5 * 2 ^ (2 * a)) * slots + 4

theorem capDominatesHybridError (a slots pc : Nat) :
    8 * slots ≤ witnessCircuitCap a slots pc := by
  unfold witnessCircuitCap
  rw [Nat.add_mul]
  omega

theorem strictAgreementByLargerCap {p q good total : Nat}
    (hpq : p ≤ q)
    (gap : (p + 2) * total < p * (2 * good)) :
    (q + 2) * total < q * (2 * good) := by
  have gt : total < 2 * good := by
    by_cases h : 2 * good ≤ total
    · have h1 := Nat.mul_le_mul_left p h
      rw [Nat.add_mul] at gap
      omega
    · exact Nat.lt_of_not_ge h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have mul := Nat.mul_le_mul_left d (Nat.le_of_lt gt)
  simp only [Nat.add_mul] at gap ⊢
  omega

#print axioms capDominatesHybridError
#print axioms strictAgreementByLargerCap
end Pilot
