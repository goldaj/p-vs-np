import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace CycleBudget

/-- All short surviving cycles belong to the original catalogue.
    Every other member spends at least K+1 private connector variables. -/
theorem budget {α : Type} {n : ℕ} (family catalogue : Finset α)
    (used : α → Finset (Fin n)) (K : ℕ)
    (short : ∀ a ∈ family, (used a).card ≤ K → a ∈ catalogue)
    (disj : ∀ a ∈ family, ∀ b ∈ family, a ≠ b → Disjoint (used a) (used b)) :
    family.card ≤ catalogue.card + n / (K+1) := by
  classical
  let small := family.filter fun a => (used a).card ≤ K
  let big := family.filter fun a => ¬ (used a).card ≤ K
  have sm : small ⊆ catalogue := by
    intro a ha
    obtain ⟨ha, hk⟩ := Finset.mem_filter.mp ha
    exact short a ha hk
  have count : (big.biUnion used).card = ∑ a ∈ big, (used a).card := by
    apply Finset.card_biUnion
    intro a ha b hb hn
    exact disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hn
  have bn : big.card * (K+1) ≤ n := by
    calc
      _ = ∑ _a ∈ big, (K+1) := by simp
      _ ≤ ∑ a ∈ big, (used a).card := by
        apply Finset.sum_le_sum
        intro a ha
        exact Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
      _ = (big.biUnion used).card := count.symm
      _ ≤ n := by simpa using Finset.card_le_univ (big.biUnion used)
  have size : small.card + big.card = family.card :=
    Finset.card_filter_add_card_filter_not (s := family) (fun a => (used a).card ≤ K)
  rw [← size]
  exact Nat.add_le_add (Finset.card_le_card sm) ((Nat.le_div_iff_mul_le (by omega)).mpr bn)

/-- Ordered choices without replacement. -/
def fall (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => fall n j * (n-j)

theorem basic (n k : ℕ) : fall n k ≤ n^k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall, pow_succ]
    exact Nat.mul_le_mul ih (by omega)

theorem first (n k : ℕ) : fall n k * (n-1) ≤ n * (n-1)^k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    cases k with
    | zero => simp [fall]
    | succ k =>
      rw [fall, Nat.mul_right_comm, pow_succ _ (k+1), ← Nat.mul_assoc]
      exact Nat.mul_le_mul ih (by omega)

/-- Cross multiplication of the first moment bound.
    Set r=6 for incidence cycles, r=3 for opposite signs. -/
theorem moment (n k r : ℕ) :
    fall n k * fall (5*n) k * r^k * (n-1) ≤ n * (5*r)^k * (n*(n-1))^k := by
  calc
    _ = fall n k * (n-1) * fall (5*n) k * r^k := by ac_rfl
    _ ≤ n * (n-1)^k * (5*n)^k * r^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (first n k) (basic (5*n) k))
    _ = _ := by simp only [Nat.mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Integer consequences of the stopping rule in the path search. -/
theorem queries (N finished active unseen tested hits : ℕ)
    (large : 1000 ≤ N) (total : N = finished + active + unseen)
    (cut : N ≤ 10 * finished) (rounding : 10 * finished ≤ N+9)
    (small : 100 * active ≤ N) (allPairs : finished * unseen ≤ tested)
    (oneNew : hits ≤ finished + active) :
    88 * (N*N) ≤ 1000 * tested ∧ 1000 * hits ≤ 111 * N := by
  have h : 88 * N ≤ 100 * unseen := by omega
  have hh := Nat.mul_le_mul cut h
  rw [show N * (88 * N) = 88 * (N*N) by ac_rfl,
      show 10 * finished * (100 * unseen) = 1000 * (finished * unseen) by
        change 10 * finished * (100 * unseen) = (10 * 100) * (finished * unseen)
        ac_rfl] at hh
  exact ⟨hh.trans (Nat.mul_le_mul_left _ allPairs), by omega⟩

end CycleBudget
