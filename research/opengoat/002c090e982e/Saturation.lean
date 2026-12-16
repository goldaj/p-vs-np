import Init

/- A reusable persistence and first-entry argument for the cyclic-band problem.
   A mark means membership in the colour that is growing. The same theorem
   applies to the opposite colour when the schedule is read backwards. -/
namespace BandCut

variable {V : Type}
abbrev Mark (V : Type) := V → Prop

def Sub (P Q : Mark V) : Prop := ∀ v, P v → Q v
def Clear (K P : Mark V) : Prop := ∀ v, K v → ¬ P v
def add (P : Mark V) (x : V) : Mark V := fun y => P y ∨ y = x

-- Each smoothing step has enough neighbours of the desired colour, and
-- takes place off the core. The first state of the schedule may be arbitrary.
inductive Smooth (K : Mark V) (ready : Mark V → V → Prop) :
    Mark V → Mark V → Prop
  | stop (P) : Smooth K ready P P
  | step {P R} (x : V) (away : ¬ K x) (legal : ready P x)
      (rest : Smooth K ready (add P x) R) : Smooth K ready P R

variable {K X : Mark V} {ready : Mark V → V → Prop} {cost : Mark V → Nat}

theorem clear_add {P : Mark V} {x : V} (h : Clear K P) (away : ¬ K x) :
    Clear K (add P x) := by
  intro v hv hmem
  cases hmem with
  | inl hp => exact h v hv hp
  | inr eq => exact away (eq ▸ hv)

-- A larger initial colour can repeat the old additions. They are idempotent.
theorem persist
    (up : ∀ P Q, Sub P Q → ∀ v, ready P v → ready Q v)
    (cheap : ∀ P v, ready P v → cost (add P v) ≤ cost P)
    {P R : Mark V} (steps : Smooth K ready P R)
    {Q : Mark V} (more : Sub P Q) (clean : Clear K Q) :
    ∃ U, Sub R U ∧ Clear K U ∧ cost U ≤ cost Q := by
  induction steps generalizing Q with
  | stop => exact ⟨Q, more, clean, Nat.le_refl _⟩
  | @step P R x away legal _ ih =>
    have inc : Sub (add P x) (add Q x) := by
      intro v hv
      exact Or.imp (more v) id hv
    obtain ⟨U, big, clear, h⟩ := ih inc (clear_add clean away)
    exact ⟨U, big, clear, Nat.le_trans h (cheap Q x (up P Q more x legal))⟩

-- A chain consists of the individual additions that remain after the cut.
inductive Chain (cost : Mark V → Nat) (peak : Nat) : Mark V → Mark V → Prop
  | stop (P) : Chain cost peak P P
  | step {P R} (x : V) (limit : cost (add P x) ≤ peak)
      (rest : Chain cost peak (add P x) R) : Chain cost peak P R

-- If all future costs were strictly below bound+2, the core could never
-- acquire its first vertex, even though X is only full after smoothing.
theorem frozen {bound peak : Nat} (small : peak < bound + 2)
    (up : ∀ P Q, Sub P Q → ∀ v, ready P v → ready Q v)
    (cheap : ∀ P v, ready P v → cost (add P v) ≤ cost P)
    (packing : ∀ U, Sub X U → Clear K U → bound ≤ cost U)
    (jump : ∀ P x, Clear K P → K x → cost P + 2 ≤ cost (add P x))
    {P R : Mark V} (smooth : Smooth K ready P R) (anchor : Sub X R)
    {Q Z : Mark V} (more : Sub P Q) (clean : Clear K Q)
    (path : Chain cost peak Q Z) : Clear K Z := by
  induction path with
  | stop => exact clean
  | @step Q Z x limit _ ih =>
    have away : ¬ K x := by
      intro hx
      obtain ⟨U, big, clear, h⟩ := persist up cheap smooth more clean
      have lower := packing U (fun v hv => big v (anchor v hv)) clear
      have increment := jump Q x clean hx
      omega
    exact ih (fun v hv => Or.inl (more v hv)) (clear_add clean away)

-- In the counting argument, a bad start spends at least r-1 units.
-- Charging each change to at most 6r starts leaves room for both windows.
theorem good_starts (r n bad good : Nat) (hr : 4 ≤ r)
    (size : 128 * (r - 2) ≤ n)
    (available : n / 2 ≤ good + bad + 4 * (r - 2) + 8*r)
    (budget : bad * (r - 1) ≤ 6*r * (4 * (r - 2))) :
    6*r ≤ good := by
  have cmp : 6*r ≤ 8*(r-1) := by omega
  have h : bad * (r - 1) ≤ (32 * (r - 2)) * (r - 1) := by
    refine Nat.le_trans budget ?_
    have a := Nat.mul_le_mul_right (4 * (r - 2)) cmp
    rw [Nat.mul_mul_mul_comm 8 (r-1) 4 (r-2), Nat.mul_comm (r-1) (r-2),
      ← Nat.mul_assoc (8*4) (r-2) (r-1)] at a
    exact a
  have ub : bad ≤ 32 * (r - 2) := Nat.le_of_mul_le_mul_right h (by omega)
  omega

end BandCut
