import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Two supporting estimates for the stationary-tail calculation.
The coefficient asymptotic and the contour argument are separate. -/
namespace StationaryTail

/-- Eliminate both delayed terms without division. -/
theorem delay_elimination {R : Type*} [CommRing R] (z B C U V : R) (L : ℕ)
    (hb : B + z ^ L * C = U) (hc : C + z ^ L * B = V) :
    (1 - z ^ (2 * L)) * B = U - z ^ L * V ∧
    (1 - z ^ (2 * L)) * C = V - z ^ L * U := by
  rw [← hb, ← hc, two_mul, pow_add]
  constructor <;> ring

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Works for the complex modulus and any multiplicative size function. -/
theorem delay_nonzero {R : Type*} [CommRing R] (z : R) (L : ℕ) (hL : 0 < L)
    (size : R → K) (hone : size 1 = 1)
    (hmul : ∀ a b, size (a * b) = size a * size b)
    (h0 : 0 ≤ size z) (h1 : size z < 1) :
    1 - z ^ (2 * L) ≠ 0 := by
  have hp : ∀ n : ℕ, size (z ^ n) = size z ^ n := by
    intro n
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  intro bad
  have eq := congrArg size (sub_eq_zero.mp bad)
  rw [hone, hp] at eq
  exact (pow_lt_one₀ h0 h1 (by omega : 2 * L ≠ 0)).ne eq.symm

/-- For q ≤ 7/10, the history charge measured in q-units is bounded. -/
theorem charge (q : K) (hq : 0 ≤ q) (h : 10 * q ≤ 7) (L : ℕ) :
    (L : K) * q ^ L ≤ 3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : q ^ L ≤ 1 := pow_le_one₀ hq (by linarith)
    rw [Nat.cast_succ, pow_succ]
    nlinarith only [h, mul_le_mul_of_nonneg_right ih hq, mul_le_mul_of_nonneg_right hp hq]

/-- The gap between the two roots gives a loss of at least q^L/2 per step. -/
theorem step_loss (q r u : K) (L : ℕ) (hq : 0 ≤ q) (hqr : q ≤ r)
    (hr : 10 * r ≤ 7) (hu : u ≤ 1) (hratio : r * u = q)
    (gap : (r - q) * (1 + r + q) = r ^ L) :
    q ^ L ≤ 2 * (1 - u) := by
  have hr0 := hq.trans hqr
  have small : r * (1 + r + q) ≤ 2 := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left hqr hr0,
      mul_le_mul_of_nonneg_right hr hr0]
  calc
    q ^ L ≤ r ^ L := pow_le_pow_left₀ hq hqr L
    _ = r * (1 + r + q) * (1 - u) := by
      rw [← gap, ← hratio]
      ring
    _ ≤ 2 * (1 - u) := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hu)

/-- A rational envelope avoids logarithms and works even for small k. -/
theorem damping (t u : K) (ht : 0 ≤ t) (hu : 0 ≤ u) (loss : t ≤ 2 * (1 - u))
    (k : ℕ) : (4 + (k : K) * t) ^ 2 * u ^ k ≤ 16 := by
  have one : (4 + t) ^ 2 * u ≤ 16 := by
    nlinarith only [mul_le_mul_of_nonneg_right loss (sq_nonneg (4 + t)),
      mul_nonneg (show 0 ≤ 6 + t by linarith) (sq_nonneg t)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ u]
    have hk : 0 ≤ (k : K) := Nat.cast_nonneg k
    have comp : (4 * (4 + ((k : K) + 1) * t)) ^ 2 ≤
        ((4 + (k : K) * t) * (4 + t)) ^ 2 := by
      apply pow_le_pow_left₀
      · exact mul_nonneg (by norm_num)
          (add_nonneg (by norm_num) (mul_nonneg (add_nonneg hk zero_le_one) ht))
      · nlinarith only [mul_nonneg hk (sq_nonneg t)]
    have bounded := mul_le_mul ih one (mul_nonneg (sq_nonneg _) hu) (by norm_num)
    have scaled := mul_le_mul_of_nonneg_right comp (mul_nonneg (pow_nonneg hu k) hu)
    nlinarith only [scaled, bounded]

/-- At x = (k+L) q^L and u = q/r, every coefficient with 0 ≤ c ≤ 11
has a contribution ≤ 11 x, and at most 176/x when x is positive. -/
theorem grid_bounds (q r u c : K) (L k : ℕ)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hr : 10 * r ≤ 7)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hratio : r * u = q)
    (gap : (r - q) * (1 + r + q) = r ^ L)
    (hc : 0 ≤ c) (hc1 : c ≤ 11) :
    let x := ((k : K) + L) * q ^ L
    let y := c * x * u ^ k
    y ≤ 11 * x ∧ x * y ≤ 176 := by
  let t := q ^ L
  let x := ((k : K) + L) * t
  have ht : 0 ≤ t := pow_nonneg hq L
  have hx : 0 ≤ x := mul_nonneg (add_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg L)) ht
  have hpow : 0 ≤ u ^ k := pow_nonneg hu k
  constructor
  · calc
      c * x * u ^ k ≤ 11 * x * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc1 hx)
          (pow_le_one₀ hu hu1) hpow (mul_nonneg (by norm_num) hx)
      _ = 11 * x := mul_one _
  · have cut : x ≤ 4 + (k : K) * t := by
      have h : (L : K) * t ≤ 3 := charge q hq (by linarith) L
      dsimp [x]
      linarith
    have decay : x ^ 2 * u ^ k ≤ 16 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx cut 2) hpow).trans
        (damping t u ht hu (step_loss q r u L hq hqr hr hu1 hratio gap) k)
    calc
      x * (c * x * u ^ k) = c * (x ^ 2 * u ^ k) := by ring
      _ ≤ c * 16 := mul_le_mul_of_nonneg_left decay hc
      _ ≤ 176 := by linarith

end StationaryTail
