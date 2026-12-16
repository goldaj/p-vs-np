import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace TreeCount
open scoped Classical

/- Each vertex prescribes the label of one parent edge as a function
   of free labels and labels of lower-level pivots. A forest rooted at
   the omitted equation in each component has exactly this form. -/
variable {V E : Type}

abbrev free (p : V → E) (e : E) : Prop := e ∉ Set.range p
def rules (p : V → E) (rhs : V → (E → Bool) → Bool) (x : E → Bool) :=
  ∀ v, x (p v) = rhs v x

def triangular (p : V → E) (level : V → Nat)
    (rhs : V → (E → Bool) → Bool) : Prop :=
  ∀ v x y, (∀ e, free p e → x e = y e) →
    (∀ w, level w < level v → x (p w) = y (p w)) → rhs v x = rhs v y

variable {p : V → E} {level : V → Nat} {rhs : V → (E → Bool) → Bool}

theorem unique (tri : triangular p level rhs) {x y : E → Bool}
    (a : rules p rhs x) (b : rules p rhs y)
    (agree : ∀ e, free p e → x e = y e) : x = y := by
  have lower (k : Nat) : ∀ v, level v < k → x (p v) = y (p v) := by
    induction k with
    | zero => intro v h; omega
    | succ k ih =>
      intro v h
      rw [a v, b v]
      exact tri v x y agree (fun w hw => ih w (by omega))
  funext e
  by_cases h : e ∈ Set.range p
  · obtain ⟨v,rfl⟩ := h
    exact lower (level v+1) v (by omega)
  exact agree e h

noncomputable def update (p : V → E) (g : V → Bool) (y : E → Bool) (e : E) :=
  if hit : e ∈ Set.range p then g (Classical.choose hit) else y e

theorem on_pivot (inj : Function.Injective p) (g : V → Bool) (y : E → Bool) (v : V) :
    update p g y (p v) = g v := by
  have h : p v ∈ Set.range p := ⟨v,rfl⟩
  rw [update, dite_eq_left h]
  exact congrArg g (inj (Classical.choose_spec h))

theorem off_pivot (g : V → Bool) (y : E → Bool) {e : E} (h : free p e) :
    update p g y e = y e := by
  rw [update, dite_eq_right h]

theorem extend (inj : Function.Injective p) (tri : triangular p level rhs)
    (y : E → Bool) (k : Nat) :
    ∃ x : E → Bool, (∀ e, free p e → x e = y e) ∧
      ∀ v, level v < k → x (p v) = rhs v x := by
  induction k with
  | zero => exact ⟨y,fun _ _ => rfl,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨x,off,solved⟩ := ih
    let g (v : V) := rhs v x
    let z := update p g y
    have hz (e : E) (a : free p e) : z e = y e := off_pivot g y a
    refine ⟨z,hz,?_⟩
    intro v hv
    have same := tri v x z (fun e he => (off e he).trans (hz e he).symm)
      (fun w hw => (solved w (by omega)).trans (on_pivot inj g y w).symm)
    exact (on_pivot inj g y v).trans same

variable [Fintype V] [Fintype E]

theorem count (inj : Function.Injective p) (tri : triangular p level rhs) :
    Fintype.card {x : E → Bool // rules p rhs x} =
      2 ^ (Fintype.card E - Fintype.card V) := by
  let restriction (x : {x : E → Bool // rules p rhs x}) (e : {e // free p e}) :=
    x.val e.val
  have bij : Function.Bijective restriction := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact unique tri x.property y.property (fun e he => congrFun h ⟨e,he⟩)
    · intro values
      let y (e : E) := if h : free p e then values ⟨e,h⟩ else false
      obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range (Finset.univ.image level)
      obtain ⟨x,off,ok⟩ := extend inj tri y k
      have a : rules p rhs x := by
        intro v
        exact ok v (Finset.mem_range.mp (hk
          (Finset.mem_image_of_mem level (Finset.mem_univ v))))
      refine ⟨⟨x,a⟩,?_⟩
      funext e
      exact (off e.val e.property).trans (dite_eq_left e.property)
  have size : Fintype.card {e // free p e} = Fintype.card E - Fintype.card V := by
    calc
      _ = Fintype.card E - Fintype.card {e // e ∈ Set.range p} :=
        Fintype.card_subtype_compl (fun e => e ∈ Set.range p)
      _ = _ := by
        exact congrArg (fun n => Fintype.card E - n)
          (Fintype.card_congr (Equiv.ofInjective p inj).symm)
  rw [Fintype.card_congr (Equiv.ofBijective restriction bij)]
  rw [Fintype.card_fun, Fintype.card_bool, size]

end TreeCount
