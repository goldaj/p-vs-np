import Mathlib.Data.Nat.Notation

theorem OG.S21ae65ff55b1c282a7e7a19ab837338e : ∀ (n m cr : ℕ), 1 ≤ n → 4 * n ≤ m → (∀ q : ℕ, 1 ≤ q → q ^ 2 * m ≤ 3 * q ^ 3 * n + cr) → m ^ 3 ≤ 256 * n ^ 2 * cr := by
  intro n m cr hn hm sample
  let q := m / (4 * n)
  have pos : 0 < 4 * n := by omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by simpa using hm)
  have lo : q * (4 * n) ≤ m := Nat.div_mul_le_self _ _
  -- Rounding down loses at most a factor of two since q is positive.
  have hi : m ≤ 8 * n * q := by
    calc
      m ≤ (q + 1) * (4 * n) :=
        Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self q))
      _ ≤ (2 * q) * (4 * n) := Nat.mul_le_mul_right _ (by omega)
      _ = 8 * n * q := by rw [show 8 = 2 * 4 by decide]; ac_rfl
  -- The error term in the sampling inequality consumes at most three quarters.
  have small : 4 * (q ^ 3 * n) ≤ q ^ 2 * m := by
    calc
      _ = q ^ 2 * (q * (4 * n)) := by rw [Nat.pow_succ q 2]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  have budget : q ^ 2 * m ≤ 4 * cr := by
    have h := sample q hq
    rw [Nat.mul_assoc 3] at h
    omega
  calc
    m ^ 3 = m * m * m := by simp [Nat.pow_succ]
    _ ≤ (8 * n * q) * (8 * n * q) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hi)
    _ = (64 * n ^ 2) * (q ^ 2 * m) := by
      rw [show 64 = 8 * 8 by decide, Nat.pow_two, Nat.pow_two]
      ac_rfl
    _ ≤ (64 * n ^ 2) * (4 * cr) := Nat.mul_le_mul_left _ budget
    _ = 256 * n ^ 2 * cr := by rw [show 256 = 64 * 4 by decide]; ac_rfl
