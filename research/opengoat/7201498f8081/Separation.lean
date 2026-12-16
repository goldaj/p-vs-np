import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/- The fourth coordinate is d in one bag and e in the other.
   Inequalities are necessary for arbitrary rational laws on named colours.
   No symmetry or independence assumption is used. -/
namespace BagSeparation

abbrev Colour := Fin 3
abbrev Word := Fin 4 → Colour
abbrev Law := Word → ℚ

def pairBit (a b : Colour) : ℕ := if a = b then 1 else 0
def triBit (a b c : Colour) : ℕ := if a = b ∧ a = c then 1 else 0

set_option maxHeartbeats 600000 in
theorem upper_nat : ∀ a b c d : Colour,
    1 + 2 * triBit a b c ≤ pairBit a b + pairBit a c + pairBit b c +
      pairBit a d + pairBit b d + pairBit c d := by decide

set_option maxHeartbeats 600000 in
theorem lower_nat : ∀ a b c e : Colour,
    pairBit a e + pairBit a b + pairBit a c ≤
      1 + triBit a b c + pairBit b e + pairBit c e := by decide

def same (a b : Colour) : ℚ := (pairBit a b : ℚ)
def mono (a b c : Colour) : ℚ := (triBit a b c : ℚ)

theorem upper_point : ∀ a b c d : Colour,
    1 + 2 * mono a b c ≤ same a b + same a c + same b c +
      same a d + same b d + same c d := by
  intro a b c d
  unfold mono same
  exact_mod_cast upper_nat a b c d

theorem lower_point : ∀ a b c e : Colour,
    same a e + same a b + same a c ≤
      1 + mono a b c + same b e + same c e := by
  intro a b c e
  unfold mono same
  exact_mod_cast lower_nat a b c e

def pair (w : Law) (i j : Fin 4) : ℚ :=
  ∑ x, w x * same (x i) (x j)

def triple (w : Law) : ℚ :=
  ∑ x, w x * mono (x 0) (x 1) (x 2)

def valid (w : Law) : Prop := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

theorem upper {w : Law} (hw : valid w) :
    1 + 2 * triple w ≤ pair w 0 1 + pair w 0 2 + pair w 1 2 +
      pair w 0 3 + pair w 1 3 + pair w 2 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left
      (upper_point (x 0) (x 1) (x 2) (x 3)) (hw.1 x))
  simp only [mul_add, mul_one, show ∀ u v : ℚ, u * (2 * v) = 2 * (u * v) from
        fun u v => mul_left_comm u 2 v, Finset.sum_add_distrib,
    ← Finset.mul_sum, hw.2] at h
  exact h

theorem lower {w : Law} (hw : valid w) :
    pair w 0 3 + pair w 0 1 + pair w 0 2 ≤
      1 + triple w + pair w 1 3 + pair w 2 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left
      (lower_point (x 0) (x 1) (x 2) (x 3)) (hw.1 x))
  simp only [mul_add, mul_one, Finset.sum_add_distrib, hw.2] at h
  exact h

/-- Eliminate a common triple under the four edge equations of a-d-b-e-c. -/
theorem separator {w v : Law} (hw : valid w) (hv : valid v)
    (ad : pair w 0 3 = 0) (bd : pair w 1 3 = 0)
    (be : pair v 1 3 = 0) (ce : pair v 2 3 = 0)
    (ab : pair v 0 1 = pair w 0 1) (ac : pair v 0 2 = pair w 0 2)
    (eq : triple w = triple v) :
    pair w 0 1 + pair w 0 2 - pair w 1 2 + 2 * pair v 0 3 - pair w 2 3 ≤ 1 := by
  linarith only [upper hw, lower hv, ad, bd, be, ce, ab, ac, eq]

theorem separated {w v : Law} (hw : valid w) (hv : valid v)
    (ad : pair w 0 3 = 0) (bd : pair w 1 3 = 0)
    (be : pair v 1 3 = 0) (ce : pair v 2 3 = 0)
    (ab : pair w 0 1 = 32/64) (ac : pair w 0 2 = 31/64)
    (bc : pair w 1 2 = 34/64) (cd : pair w 2 3 = 2/64)
    (ab' : pair v 0 1 = 32/64) (ac' : pair v 0 2 = 31/64)
    (ae : pair v 0 3 = 22/64) :
    triple w ≤ 35/128 ∧ 42/128 ≤ triple v ∧ triple w ≠ triple v := by
  have u : triple w ≤ 35/128 := by linarith only [upper hw, ad, bd, ab, ac, bc, cd]
  have l : 42/128 ≤ triple v := by linarith only [lower hv, be, ce, ab', ac', ae]
  exact ⟨u, l, by intro e; linarith only [e,u,l]⟩

/-- One-sided perturbations suffice. The coefficient norm is six. -/
theorem robust {ab ac bc ae cd eps : ℚ} (small : eps < 7/384)
    (h1 : 32/64-eps ≤ ab) (h2 : 31/64-eps ≤ ac) (h3 : bc ≤ 34/64+eps)
    (h4 : 22/64-eps ≤ ae) (h5 : cd ≤ 2/64+eps) :
    1 < ab + ac - bc + 2 * ae - cd := by
  linarith

end BagSeparation
