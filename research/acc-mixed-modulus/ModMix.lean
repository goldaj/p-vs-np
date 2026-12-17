import Std

namespace ModMix

def ones : List Bool → Nat
  | [] => 0
  | x :: xs => (if x then 1 else 0) + ones xs

def copies : Nat → List Bool → List Bool
  | 0, _ => []
  | k + 1, xs => xs ++ copies k xs

theorem ones_append (xs ys : List Bool) :
    ones (xs ++ ys) = ones xs + ones ys := by
  induction xs with
  | nil => simp [ones]
  | cons x xs ih => simp [ones, ih, Nat.add_assoc]

theorem ones_copies (k : Nat) (xs : List Bool) :
    ones (copies k xs) = k * ones xs := by
  induction k with
  | zero => simp [copies, ones]
  | succ k ih => simp [copies, ones_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Product modulus on copied occurrences implements the old zero-residue gate. -/
theorem mod_product (d k : Nat) (hk : 0 < k) (xs : List Bool) :
    d * k ∣ ones (copies k xs) ↔ d ∣ ones xs := by
  rw [ones_copies]
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h
    refine ⟨q, ?_⟩
    have e : k * ones xs = k * (d * q) := by
      calc
        k * ones xs = (d * k) * q := hq
        _ = k * (d * q) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hk e
  · intro h
    obtain ⟨q, hq⟩ := h
    refine ⟨q, ?_⟩
    rw [hq]
    ac_rfl

#print axioms mod_product

end ModMix
