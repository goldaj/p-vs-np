import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Factorial.Basic

/- A common model of the two deletion examples, after alignment by the unique
   signed map on the ternary part. The note proves that rigidity and checks
   that each operation really gives this partition. -/
namespace DeletedMarkers

abbrev Bits (k : ℕ) := Fin k → Bool

-- At index i the two witnesses have opposite signs on the assigned variable.
-- The positive clause survives exactly when its bit is false.
def seen {k : ℕ} (x : Bits k) (i : Fin k) (negative : Bool) : Prop :=
  (if negative then !(x i) else x i) = false

theorem witness {k : ℕ} (x : Bits k) (i : Fin k) (b : Bool) :
    seen x i b ↔ x i = b := by
  cases b <;> cases h : x i <;> simp [seen, h]

theorem raw_decode {k : ℕ} (x y : Bits k)
    (same : ∀ i b, seen x i b ↔ seen y i b) : x = y := by
  funext i
  exact ((witness y i (x i)).mp ((same i (x i)).mp
    ((witness x i (x i)).mpr rfl))).symm

-- None is the common surviving core, some x is a connected intact residual.
def outcome {k : ℕ} (w : Bool) (x : Bits k) : Option (Bits k) :=
  if w then none else some x

theorem partition {k : ℕ} (w v : Bool) (x y : Bits k) :
    outcome w x = outcome v y ↔
      (w = true ∧ v = true) ∨ (w = false ∧ v = false ∧ x = y) := by
  cases w <;> cases v <;> simp [outcome]

theorem all_classes {k : ℕ} (c : Option (Bits k)) :
    ∃ (w : Bool) (x : Bits k), outcome w x = c := by
  cases c with
  | none => exact ⟨true, fun _ => false, rfl⟩
  | some x => exact ⟨false, x, rfl⟩

theorem bit_count (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by
  simp [Bits]

theorem class_count (k : ℕ) : Fintype.card (Option (Bits k)) = 2 ^ k + 1 := by
  rw [Fintype.card_option, bit_count]

-- Any decoder with the reduced class and a fixed-length record must recover
-- x even on the single class for w = true.
theorem necessary {k b : ℕ} (log : Bits k → Bits b)
    (decode : Option (Bits k) → Bits b → Bits k)
    (correct : ∀ x, decode (outcome true x) (log x) = x) : k ≤ b := by
  have inj : Function.Injective log := by
    intro x y heq
    have hx : decode none (log x) = x := correct x
    have hy : decode none (log y) = y := correct y
    rw [heq] at hx
    exact hx.symm.trans hy
  have h := Fintype.card_le_of_injective log inj
  rw [bit_count, bit_count] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem sufficient {k : ℕ} (w : Bool) (x : Bits k) :
    ((outcome w x).isNone, (outcome w x).getD x) = (w, x) := by
  cases w <;> rfl

theorem padded_at_twenty :
    2 ^ 45 * Nat.factorial 45 < (2 : ℕ) ^ 400 := by
  rw [show (400 : ℕ) = 200 + 200 from rfl, Nat.pow_add]
  decide

end DeletedMarkers
