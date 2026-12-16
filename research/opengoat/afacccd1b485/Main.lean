import Init

theorem OG.S789f489979b171b430a98661895915cc : ∀ (l r : List Bool),
let push := fun (l : List Bool) (b : Bool) ↦ if l.head? = some (!b) then l.tail else b :: l
(∀ b ∈ l, ∀ d ∈ l, b = d) → ∀ b ∈ r.foldl push l, ∀ d ∈ r.foldl push l, b = d := by
  intro l r push
  -- One update preserves pairwise equality of the remaining entries.
  have step (s : List Bool) (x : Bool)
      (hs : ∀ b ∈ s, ∀ d ∈ s, b = d) :
      ∀ b ∈ push s x, ∀ d ∈ push s x, b = d := by
    cases s with
    | nil => simp [push]
    | cons a t =>
      by_cases cancel : a = !x
      · have pop : push (a :: t) x = t := by simp [push, cancel]
        rw [pop]
        intro b hb d hd
        exact hs b (List.mem_cons_of_mem _ hb) d (List.mem_cons_of_mem _ hd)
      · have same : a = x := by
          cases a <;> cases x <;> simp_all
        have add : push (a :: t) x = x :: a :: t := by simp [push, cancel]
        have all_eq : ∀ b ∈ push (a :: t) x, b = a := by
          rw [add]
          intro b hb
          rcases List.mem_cons.mp hb with eq | old
          · exact eq.trans same.symm
          · exact hs b old a (List.mem_cons_self ..)
        intro b hb d hd
        exact (all_eq b hb).trans (all_eq d hd).symm
  -- The induction hypothesis must allow the updated starting stack.
  induction r generalizing l with
  | nil => exact fun h => h
  | cons x xs ih =>
    intro h
    exact ih (push l x) (step l x h)
