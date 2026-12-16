import Lean

namespace SCCOrientation

variable {V : Type} (neg : V → V) (E : V → V → Prop)

def Orient (rank : V → Nat) (x : V) : Prop :=
  rank (neg x) < rank x

theorem preservesImplication
    (rank : V → Nat)
    (contra : ∀ x y, E x y → E (neg y) (neg x))
    (monotone : ∀ x y, E x y → rank x ≤ rank y)
    (x y : V) (xy : E x y)
    (hx : Orient neg rank x) : Orient neg rank y := by
  exact Nat.lt_of_le_of_lt (monotone (neg y) (neg x) (contra x y xy))
    (Nat.lt_of_lt_of_le hx (monotone x y xy))

theorem oppositePolarity
    (rank : V → Nat) (invol : ∀ x, neg (neg x) = x)
    (separate : ∀ x, rank x ≠ rank (neg x)) (x : V) :
    Orient neg rank (neg x) ↔ ¬ Orient neg rank x := by
  unfold Orient
  rw [invol x]
  exact ⟨fun h k => (Nat.lt_asymm h k), fun h =>
    (Nat.lt_or_gt_of_ne (separate x)).resolve_right h⟩

theorem realizesGivenOrientation
    (rank : V → Nat) (value : V → Bool) (invol : ∀ x, neg (neg x) = x)
    (negates : ∀ x, value (neg x) = !value x)
    (forward : ∀ x, value x = false → rank x < rank (neg x))
    (x : V) : Orient neg rank x ↔ value x = true := by
  cases h : value x with
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    exact Nat.lt_asymm (forward x h)
  | true =>
    simp only [iff_true]
    have hn : value (neg x) = false := by simp [negates x, h]
    simpa [Orient, invol x] using forward (neg x) hn

-- A monotone Boolean label prevents all paths back from true to false.
inductive StepPath (R : V → V → Prop) : V → V → Prop
  | nil (x : V) : StepPath R x x
  | cons {x y z : V} : R x y → StepPath R y z → StepPath R x z

theorem pathPreservesTruth {R : V → V → Prop} (value : V → Bool)
    (closed : ∀ x y, R x y → value x = true → value y = true)
    {x y : V} (path : StepPath R x y) :
    value x = true → value y = true := by
  induction path with
  | nil => exact id
  | cons edge _ ih => exact fun hx => ih (closed _ _ edge hx)

theorem noCycleUsingInsertedEdge
    (value : V → Bool)
    (closed : ∀ x y, E x y → value x = true → value y = true)
    {x y : V} (hx : value x = false) (hy : value y = true)
    (rest : StepPath (fun a b => E a b ∨ (value a = false ∧ value b = true)) y x) :
    False := by
  have preserve : ∀ a b, (E a b ∨ (value a = false ∧ value b = true)) →
      value a = true → value b = true := by
    intro a b edge ha
    exact edge.elim (fun h => closed a b h ha) (fun h => h.2)
  have nowTrue := pathPreservesTruth _ preserve rest hy
  rw [hx] at nowTrue
  contradiction

end SCCOrientation
