import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

namespace IndexAnswerWitness

abbrev Indices (m : Fin d → Nat) := (b : Fin d) → Fin (m b)
abbrev Data (m : Fin d → Nat) := (b : Fin d) → Fin (m b) → Bool
abbrev Answer (d : Nat) := Fin d → Bool

def chosen {m : Fin d → Nat} (j : Indices m) (a : Answer d) : Data m :=
  fun b h => if h = j b then a b else !(a b)

def indexTuple {m : Fin d → Nat} (i : Indices m) (x : Data m) : Answer d :=
  fun b => x b (i b)

theorem index_eq {m : Fin d → Nat} (i j : Indices m) (a : Answer d) :
    indexTuple i (chosen j a) = a ↔ i = j := by
  constructor
  · intro h
    funext b
    by_contra hne
    have hh := congrFun h b
    cases hb : a b <;> simp [indexTuple, chosen, hne, hb] at hh
  · intro h
    subst i
    funext b
    simp [indexTuple, chosen]

theorem public_leaf_lower {m : Fin d → Nat} {L : Type} [Fintype L]
    (tr : Indices m → Data m → L) (out : L → Answer d)
    (sound : ∀ i x, out (tr i x) = indexTuple i x)
    (cross : ∀ i j x y, tr i x = tr j y → tr i y = tr i x) :
    Fintype.card (Answer d × Indices m) ≤ Fintype.card L := by
  exact Fintype.card_le_of_injective (fun z : Answer d × Indices m =>
    tr z.2 (chosen z.2 z.1)) (by
      intro x y heq
      have hx : out (tr x.2 (chosen x.2 x.1)) = x.1 :=
        (sound _ _).trans ((index_eq x.2 x.2 x.1).2 rfl)
      have hy : out (tr y.2 (chosen y.2 y.1)) = y.1 :=
        (sound _ _).trans ((index_eq y.2 y.2 y.1).2 rfl)
      have ha : x.1 = y.1 := hx.symm.trans ((congrArg out heq).trans hy)
      have ht := cross _ _ _ _ heq
      have hh : indexTuple x.2 (chosen y.2 y.1) = y.1 :=
        (sound _ _).symm.trans ((congrArg out ht).trans (hx.trans ha))
      exact Prod.ext ha ((index_eq x.2 y.2 y.1).1 hh))

theorem private_leaf_lower {m : Fin d → Nat} {L : Type} [Fintype L]
    (tr : Indices m → Data m → L) (out : L → Data m → Answer d)
    (sound : ∀ i x, out (tr i x) x = indexTuple i x)
    (cross : ∀ i j x y, tr i x = tr j y → tr i y = tr i x) :
    Fintype.card (Indices m) ≤ Fintype.card L := by
  let a : Answer d := fun _ => true
  exact Fintype.card_le_of_injective (fun i : Indices m => tr i (chosen i a)) (by
    intro i j heq
    have hj : out (tr j (chosen j a)) (chosen j a) = a :=
      (sound _ _).trans ((index_eq j j a).2 rfl)
    have ht : tr i (chosen j a) = tr j (chosen j a) :=
      (cross _ _ _ _ heq).trans heq
    have hh : indexTuple i (chosen j a) = a :=
      (sound _ _).symm.trans ((congrArg (fun l => out l (chosen j a)) ht).trans hj)
    exact (index_eq i j a).1 hh)

end IndexAnswerWitness

#print axioms IndexAnswerWitness.index_eq
#print axioms IndexAnswerWitness.public_leaf_lower
#print axioms IndexAnswerWitness.private_leaf_lower
