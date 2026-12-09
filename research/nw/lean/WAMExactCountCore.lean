/- Self-authored arithmetic precheck, not the OpenGoat pack. -/
namespace Pilot

theorem boolIndicatorSum {α : Type} (xs : List α) (f : α → Bool) :
    (xs.map (fun x => if f x then (1:Nat) else 0)).sum = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    exact Nat.add_comm _ _

theorem exactCountModulo {α : Type} (xs : List α) (f : α → Bool)
    (y : α → Nat) (m : Nat) (hm : xs.length < m)
    (indicator : ∀ i ∈ xs, y i = if f i then 1 else 0) :
    ((xs.map y).sum) % m = xs.countP f := by
  have hmap := List.map_congr_left indicator
  rw [hmap, boolIndicatorSum, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt List.countP_le_length hm

theorem exactCongruentCountModulo {α : Type} (xs : List α) (f : α → Bool)
    (y : α → Nat) (m : Nat) (hm : xs.length < m)
    (indicator : ∀ i ∈ xs, y i % m = if f i then 1 else 0) :
    ((xs.map y).sum) % m = xs.countP f := by
  have lift (zs : List α) :
      ((zs.map y).sum) % m = ((zs.map (fun z => y z % m)).sum) % m := by
    induction zs with
    | nil => rfl
    | cons h t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod (y h), ih]
      conv => rhs; rw [Nat.add_mod (y h % m), Nat.mod_mod]
  rw [lift]
  exact exactCountModulo xs f (fun x => y x % m) m hm indicator

#print axioms exactCountModulo
#print axioms exactCongruentCountModulo
end Pilot
