import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic

/- A signed occurrence is a slot of one indexed triple.
   Variables may repeat, including with opposite signs. -/
namespace PureCore

variable {V C : Type}
abbrev Slot (C : Type) := C × Fin 3
abbrev Formula (V C : Type) := Slot C → V × Bool

def Stable (f : Formula V C) (X : V → Prop) : Prop :=
  ∀ v, X v → ∀ b : Bool, ∃ c i,
    f (c, i) = (v, b) ∧ ∀ j, X (f (c, j)).1

def Greatest (f : Formula V C) (X : V → Prop) : Prop :=
  Stable f X ∧ ∀ Y, Stable f Y → ∀ v, Y v → X v

/-- Replacing internal triples while keeping both signs of every core
    variable present cannot enlarge or shrink the greatest stable set. -/
theorem resample {f g : Formula V C} {X : V → Prop}
    (prior : Greatest f X) (inside : Stable g X)
    (outside : ∀ c, (∀ j, X (g (c, j)).1) ∨ ∀ j, g (c, j) = f (c, j)) :
    Greatest g X := by
  refine ⟨inside, ?_⟩
  intro Y hy v hv
  have stable : Stable f (fun w => X w ∨ Y w) := by
    intro w hw b
    by_cases hx : X w
    · obtain ⟨c,i,hi,hc⟩ := prior.1 w hx b
      exact ⟨c,i,hi,fun j => Or.inl (hc j)⟩
    · obtain ⟨c,i,hi,hc⟩ := hy w (hw.resolve_left hx) b
      rcases outside c with h | h
      · have hk := h i
        rw [hi] at hk
        exact (hx hk).elim
      · refine ⟨c,i,(h i).symm.trans hi,?_⟩
        intro j
        rw [← h j]
        exact Or.inr (hc j)
  exact prior.2 _ stable v (Or.inr hv)

variable (f : Formula V C) (gone seed : V → Prop) (sign : V → Bool)

def Marked (p : Slot C) : Prop :=
  gone (f p).1 ∧ ¬seed (f p).1 ∧ (f p).2 = sign (f p).1

def Supply (p : Slot C) : Prop :=
  gone (f p).1 ∧ ¬Marked f gone seed sign p

/-- When a marked sign is absent at its deletion, *each* of its
    original occurrences lies in a clause hit by an earlier deletion.
    This also holds if the variable is isolated at that step. -/
def Earlier (rank : V → ℕ) : Prop :=
  ∀ c i, Marked f gone seed sign (c,i) →
    ∃ j, gone (f (c,j)).1 ∧ rank (f (c,j)).1 < rank (f (c,i)).1

/-- Descending within the same triple finds a supply slot.
    Two marked slots can use the very same supply. -/
theorem cover (rank : V → ℕ) (h : Earlier f gone seed sign rank)
    (c : C) (i : Fin 3) (hm : Marked f gone seed sign (c,i)) :
    ∃ j, j ≠ i ∧ Supply f gone seed sign (c,j) := by
  have key : ∀ n k, rank (f (c,k)).1 = n →
      Marked f gone seed sign (c,k) → ∃ j, Supply f gone seed sign (c,j) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k he hk
      obtain ⟨j,hg,hlt⟩ := h c k hk
      by_cases hj : Marked f gone seed sign (c,j)
      · exact ih _ (hlt.trans_le he.le) j rfl hj
      · exact ⟨j,hg,hj⟩
  obtain ⟨j,hj⟩ := key _ i rfl hm
  exact ⟨j,fun e => hj.2 (e.symm ▸ hm),hj⟩

open Finset
variable [DecidableEq C]

def around (p : Slot C) : Finset (Slot C) :=
  (univ.erase p.2).image (fun j => (p.1, j))

theorem around_card (p : Slot C) : (around p).card ≤ 2 := by
  refine card_image_le.trans ?_
  rw [card_erase_of_mem (mem_univ _)]
  decide

def available (U : Finset (Slot C)) := U.biUnion around

theorem capacity (U : Finset (Slot C)) : (available U).card ≤ 2 * U.card := by
  unfold available
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    rw [biUnion_insert, card_insert_of_notMem hp]
    have h := card_union_le (around p) (U.biUnion around)
    have h' := around_card p
    omega

theorem locations (rank : V → ℕ) (h : Earlier f gone seed sign rank)
    {U : Finset (Slot C)} (supply : ∀ p, Supply f gone seed sign p → p ∈ U)
    (p : Slot C) (hm : Marked f gone seed sign p) : p ∈ available U := by
  obtain ⟨c,i⟩ := p
  obtain ⟨j,hji,hj⟩ := cover f gone seed sign rank h c i hm
  apply mem_biUnion.mpr
  refine ⟨(c,j),supply _ hj,?_⟩
  exact mem_image.mpr ⟨i,mem_erase.mpr ⟨Ne.symm hji,mem_univ i⟩,rfl⟩

/-- Sampling D distinct positions without replacement costs at most
    (a/b)^D when a of b positions are admissible. Cross-multiplied. -/
theorem sampling (a b D : ℕ) (h : a ≤ b) :
    a.descFactorial D * b^D ≤ b.descFactorial D * a^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have step : (a-D)*b ≤ (b-D)*a := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm a b]
      have hd := Nat.mul_le_mul_left D h
      omega
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((a-D)*b) * (a.descFactorial D * b^D) := by ac_rfl
      _ ≤ ((b-D)*a) * (b.descFactorial D * a^D) := Nat.mul_le_mul step ih
      _ = _ := by ac_rfl

end PureCore
