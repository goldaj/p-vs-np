import Init

/- The assignment-dependent binary markers have a common positive literal z.
The ternary backbone and its rigidity are treated separately in the note. -/
namespace UnitCollision

def endpoint (i : Nat) (bit : Bool) : Nat := 4 + 2 * i + bit.toNat

def markers {k : Nat} (x : Fin k → Bool) (j : Nat) : Prop :=
  ∃ i : Fin k, endpoint i.val (x i) = j

theorem read_bit {k : Nat} (x : Fin k → Bool) (i : Fin k) :
    markers x (endpoint i.val true) ↔ x i = true := by
  constructor
  · rintro ⟨j, h⟩
    cases hj : x j with
    | false =>
        simp [endpoint, hj] at h
        omega
    | true =>
        have same : j = i := by
          simp [endpoint, hj] at h
          apply Fin.ext
          omega
        exact same ▸ hj
  · intro h
    exact ⟨i, by rw [h]⟩

theorem decode {k : Nat} (x y : Fin k → Bool)
    (same : ∀ j, markers x j ↔ markers y j) : x = y := by
  funext i
  have h := same (endpoint i.val true)
  rw [read_bit, read_bit] at h
  cases hx : x i <;> cases hy : y i <;> simp_all

-- A satisfied binary clause disappears, otherwise an assignment to z
-- leaves the other endpoint as a unit.
def remaining {k : Nat} (x : Fin k → Bool) (z : Bool) (j : Nat) : Prop :=
  z = false ∧ markers x j

theorem forced {k : Nat} (x y : Fin k → Bool) (j : Nat) :
    (remaining x true j ↔ remaining y true j) ∧ ¬ remaining x true j := by
  simp [remaining]

-- Enumerate suffixes by an index without relying on classical choice.
def suffix : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, t => decide (t % 2 = 1) :: suffix n (t / 2)

theorem suffix_length (n t : Nat) : (suffix n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [suffix, ih]

theorem distinct (n i j : Nat) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (same : suffix n i = suffix n j) : i = j := by
  induction n generalizing i j with
  | zero => simp at hi hj; omega
  | succ n ih =>
      rw [Nat.pow_succ] at hi hj
      simp only [suffix, List.cons.injEq] at same
      have half := ih (i / 2) (j / 2) (by omega) (by omega) same.2
      have bit : (i % 2 = 1 ↔ j % 2 = 1) := by
        simpa using congrArg (fun b : Bool => b = true) same.1
      omega

theorem suffix_complete (w : List Bool) :
    ∃ t, t < 2 ^ w.length ∧ suffix w.length t = w := by
  induction w with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b w ih =>
      obtain ⟨t, h, hword⟩ := ih
      rw [List.length_cons, Nat.pow_succ]
      refine ⟨2 * t + b.toNat, ?_, ?_⟩
      · cases b <;> simp <;> omega
      · rw [suffix, show (2 * t + b.toNat) / 2 = t by cases b <;> simp <;> omega, hword]
        cases b <;> simp

end UnitCollision
