/- Exact decision and score for one fixed NW-hybrid conditioning. -/
namespace Pilot

def scoreBit (b : Bool) : Int := if b then 1 else 0

def predictBit (tie d0 d1 : Bool) : Bool :=
  if d0 == d1 then tie else d1

def acceptGap (truth d0 d1 : Bool) : Int :=
  2 * scoreBit (if truth then d1 else d0) - scoreBit d0 - scoreBit d1

theorem twoTieScores (truth d0 d1 : Bool) :
    scoreBit (predictBit false d0 d1 == truth) +
      scoreBit (predictBit true d0 d1 == truth) =
    1 + acceptGap truth d0 d1 := by
  cases truth <;> cases d0 <;> cases d1 <;> decide

theorem gapComplement (truth d0 d1 : Bool) :
    acceptGap truth (!d0) (!d1) = -(acceptGap truth d0 d1) := by
  cases truth <;> cases d0 <;> cases d1 <;> decide

def total {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + total xs f

theorem totalTieScores {α : Type} (xs : List α) (truth d0 d1 : α → Bool) :
    total xs (fun x => scoreBit (predictBit false (d0 x) (d1 x) == truth x)) +
      total xs (fun x => scoreBit (predictBit true (d0 x) (d1 x) == truth x)) =
    Int.ofNat xs.length + total xs (fun x => acceptGap (truth x) (d0 x) (d1 x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := twoTieScores (truth x) (d0 x) (d1 x)
    change _ + total xs _ + (_ + total xs _) =
      Int.ofNat (xs.length + 1) + (_ + total xs _)
    have cast : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
    rw [cast]
    dsimp only at *
    omega

theorem fixTieBit {α : Type} (xs : List α) (truth d0 d1 : α → Bool) :
    ∃ b : Bool, Int.ofNat xs.length +
      total xs (fun x => acceptGap (truth x) (d0 x) (d1 x)) ≤
      2 * total xs (fun x => scoreBit (predictBit b (d0 x) (d1 x) == truth x)) := by
  let score (b : Bool) :=
    total xs (fun x => scoreBit (predictBit b (d0 x) (d1 x) == truth x))
  have h : score false + score true =
      Int.ofNat xs.length + total xs (fun x => acceptGap (truth x) (d0 x) (d1 x)) :=
    totalTieScores xs truth d0 d1
  by_cases le : score false ≤ score true
  · exact ⟨true, by change _ ≤ 2 * score true; omega⟩
  · exact ⟨false, by change _ ≤ 2 * score false; omega⟩

#print axioms twoTieScores
#print axioms gapComplement
#print axioms totalTieScores
#print axioms fixTieBit

theorem totalUpper {α : Type} (xs : List α) (f : α → Int) (cap : Int)
    (bound : ∀ x ∈ xs, f x ≤ cap) :
    total xs f ≤ Int.ofNat xs.length * cap := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := bound x (by simp)
    have htail := ih (fun y hy => bound y (by simp [hy]))
    change f x + total xs f ≤ Int.ofNat (xs.length + 1) * cap
    have cast : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
    rw [cast, Int.add_mul, Int.one_mul]
    omega

theorem fixConditioning {α : Type} (xs : List α) (f : α → Int) (cap : Int)
    (gap : Int.ofNat xs.length * cap < total xs f) :
    ∃ x ∈ xs, cap < f x := by
  classical
  by_cases h : ∃ x ∈ xs, cap < f x
  · exact h
  · have hb := totalUpper xs f cap (fun x hx =>
        Int.le_of_not_gt (fun hn => h ⟨x, hx, hn⟩))
    exact False.elim ((Int.not_lt_of_ge hb) gap)

#print axioms totalUpper
#print axioms fixConditioning
end Pilot
