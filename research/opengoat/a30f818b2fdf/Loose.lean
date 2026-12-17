import Mathlib.Data.Nat.Factorial.Basic

/- A degree list describes the private variables in a proposed family
   of disjoint loose cycles. All slots are distinguishable. -/
namespace Loose

def ways : List ℕ → ℕ
  | [] => 1
  | d :: ds => d * (d-1) * ways ds

def extra : List ℕ → ℕ
  | [] => 0
  | d :: ds => d - 2 + extra ds

def denom (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => denom B k * (B-(2*k+1))

/-- The extra required placements compensate even for ignoring signs
    and freely choosing two ordered occurrences at every vertex. -/
theorem degree_two_plus (r : ℕ) : (r+2)*(r+1) ≤ 2 * 10^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right 10 ih)
    calc
      _ ≤ ((r+1)*10)*(r+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ac_rfl

theorem degree (d : ℕ) : d*(d-1) ≤ 2 * 10^(d-2) := by
  match d with
  | 0 => decide
  | 1 => decide
  | r+2 => exact degree_two_plus r

theorem all_choices (ds : List ℕ) :
    ways ds ≤ 2^ds.length * 10^(extra ds) := by
  induction ds with
  | nil => simp [ways, extra]
  | cons d ds ih =>
    rw [ways, extra, List.length_cons, Nat.pow_succ, Nat.pow_add]
    refine Nat.le_trans (Nat.mul_le_mul (degree d) ih) ?_
    exact Nat.le_of_eq (by ac_rfl)

theorem pair_slots {B n k : ℕ} (hB : 12*n ≤ B) (hk : k ≤ n) :
    (10*n)^k ≤ denom B k := by
  induction k with
  | zero => simp [denom]
  | succ k ih =>
    rw [denom, Nat.pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

/-- There are k third positions inside the selected triples. -/
theorem spares {B k : ℕ} (hB : 10*k ≤ B) (r : ℕ) :
    10^r * k.descFactorial r ≤ B.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc
      _ = (10*(k-r)) * (10^r * k.descFactorial r) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

/-- After multiplying by at most n^k choices of private set and successor
    permutation, the probability estimate is bounded by (2/5)^k.
    The inequality is cross-multiplied. A requirement of more than k
    spare positions is impossible and has zero numerator. -/
theorem union_bound {B n : ℕ} (ds : List ℕ)
    (hB : 12*n ≤ B) (hk : ds.length ≤ n) :
    let k := ds.length
    let r := extra ds
    n^k * ways ds * 2^k * k.descFactorial r * 5^k ≤
      2^k * (denom B k * (B-2*k).descFactorial r) := by
  let k := ds.length
  let r := extra ds
  have hp := pair_slots hB hk
  have hs := spares (show 10*k ≤ B-2*k from by unfold k; omega) r
  change n^k * ways ds * 2^k * k.descFactorial r * 5^k ≤ _
  calc
    _ ≤ n^k * (2^k * 10^r) * 2^k * k.descFactorial r * 5^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (all_choices ds))))
    _ = 2^k * ((10*n)^k * (10^r * k.descFactorial r)) := by
      rw [show 10*n = 2*5*n by omega, Nat.mul_pow, Nat.mul_pow]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hs)

end Loose
