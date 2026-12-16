/- An abstract correctness proof for a finite collection of routes in a DAG.
   Vertices are topological ranks. The input supplies a selector that picks
   an earliest active index, with any fixed tie rule. No Mathlib imports. -/

namespace TipSearch

variable {I : Type}

inductive Move (edge : Nat → Nat → Prop) (goal v : Nat) : Option Nat → Prop where
  | retire : v = goal → Move edge goal v none
  | advance (w : Nat) : v ≠ goal → edge v w → v < w → Move edge goal v (some w)

inductive Route (edge : Nat → Nat → Prop) (goal : Nat) : Option Nat → List Nat → Prop where
  | retired : Route edge goal none []
  | cons {v d xs} : Move edge goal v d → Route edge goal d xs →
      Route edge goal (some v) (v :: xs)

variable {edge : Nat → Nat → Prop} {goal : I → Nat} {apart : I → I → Prop}

theorem Route.lower {g : Nat} {d : Option Nat} {xs : List Nat}
    (p : Route edge g d xs) (x : Nat) (hx : x ∈ xs) :
    ∃ v, d = some v ∧ v ≤ x := by
  induction p with
  | retired => simp at hx
  | @cons v d xs move tail ih =>
    refine ⟨v, rfl, ?_⟩
    rcases List.mem_cons.mp hx with h | h
    · exact Nat.le_of_eq h.symm
    · obtain ⟨w, hw, hwx⟩ := ih h
      subst d
      cases move with
      | advance _ _ _ up => exact Nat.le_trans (Nat.le_of_lt up) hwx

structure Family (edge : Nat → Nat → Prop) (goal : I → Nat) (apart : I → I → Prop)
    (t : I → Option Nat) (p : I → List Nat) : Prop where
  path : ∀ i, Route edge (goal i) (t i) (p i)
  separate : ∀ i j, apart i j → ∀ x, x ∈ p i → x ∈ p j → False

def update [DecidableEq I] {A : Type} (f : I → A) (i : I) (v : A) (j : I) :=
  if j = i then v else f j

def EmptyTips (t : I → Option Nat) := ∀ i, t i = none

def SelectsFirst (pick : (I → Option Nat) → I) :=
  ∀ t, ¬ EmptyTips t → ∃ v, t (pick t) = some v ∧ ∀ j y, t j = some y → v ≤ y

-- None is larger than every rank. Prefer the earlier index on a tie.
def prefer (t : I → Option Nat) (i j : I) : I :=
  match t i, t j with
  | none, _ => j
  | some _, none => i
  | some v, some w => if v ≤ w then i else j

def noLater (a b : Option Nat) : Prop :=
  ∀ y, b = some y → ∃ x, a = some x ∧ x ≤ y

theorem prefer_min (t : I → Option Nat) (i j : I) :
    noLater (t (prefer t i j)) (t i) ∧ noLater (t (prefer t i j)) (t j) := by
  cases hi : t i with
  | none =>
    simp [prefer, hi, noLater]
    exact fun y hy => ⟨y, hy, Nat.le_refl y⟩
  | some v =>
    cases hj : t j with
    | none => simp [prefer, hi, hj, noLater]
    | some w =>
      by_cases le : v ≤ w
      · simp [prefer, hi, hj, le, noLater]
      · have rev : w ≤ v := by omega
        simp [prefer, hi, hj, le, rev, noLater]

def choose (indices : List I) (fallback : I) (t : I → Option Nat) :=
  indices.foldr (prefer t) fallback

theorem choose_min (indices : List I) (fallback : I) (t : I → Option Nat) :
    ∀ j ∈ indices, noLater (t (choose indices fallback t)) (t j) := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    intro j hj
    have h := prefer_min t i (choose is fallback t)
    rcases List.mem_cons.mp hj with rfl | mem
    · exact h.1
    · intro y hy
      obtain ⟨x, hx, xy⟩ := ih j mem y hy
      obtain ⟨w, hw, wx⟩ := h.2 x hx
      exact ⟨w, hw, Nat.le_trans wx xy⟩

theorem choose_first (indices : List I) (cover : ∀ i, i ∈ indices) (fallback : I) :
    SelectsFirst (choose indices fallback) := by
  intro t active
  have h := choose_min indices fallback t
  cases eq : t (choose indices fallback t) with
  | none =>
    exfalso
    apply active
    intro j
    cases hj : t j with
    | none => rfl
    | some y =>
      obtain ⟨_, hx, _⟩ := h j (cover j) y hj
      rw [eq] at hx
      contradiction
  | some v =>
    refine ⟨v, rfl, ?_⟩
    intro j y hj
    obtain ⟨x, hx, xy⟩ := h j (cover j) y hj
    rw [eq] at hx
    exact Option.some.inj hx ▸ xy

variable [DecidableEq I]

-- A derivation gives the successive choices on a successful search branch.
inductive Run (edge : Nat → Nat → Prop) (goal : I → Nat) (apart : I → I → Prop)
    (pick : (I → Option Nat) → I) : (I → Option Nat) → Prop where
  | finish {t} : EmptyTips t → Run edge goal apart pick t
  | step {t i v d} : pick t = i → t i = some v → (∀ j y, t j = some y → v ≤ y) →
      (∀ j, apart i j → t j ≠ some v) → Move edge (goal i) v d →
      (∀ j, apart i j → ∀ w, d = some w → t j ≠ some w) →
      Run edge goal apart pick (update t i d) → Run edge goal apart pick t

variable {pick : (I → Option Nat) → I}

theorem sound (symm : ∀ i j, apart i j → apart j i) (irrefl : ∀ i, ¬apart i i)
    {t : I → Option Nat} (run : Run edge goal apart pick t) :
    ∃ p, Family edge goal apart t p := by
  induction run with
  | @finish t empty =>
    refine ⟨fun _ => [], fun i => ?_, ?_⟩
    · rw [empty i]
      exact .retired
    · simp
  | @step t i v d chosen current first clear move next tail ih =>
    obtain ⟨p, hp⟩ := ih
    have later : ∀ j, apart i j → v ∉ p j := by
      intro j conflict member
      have ne : j ≠ i := fun e => irrefl i (e ▸ conflict)
      obtain ⟨y, hy, le⟩ := (hp.path j).lower v member
      have hj : t j = some y := by simpa [update, ne] using hy
      have ey := Nat.le_antisymm le (first j y hj)
      exact clear j conflict (ey ▸ hj)
    refine ⟨update p i (v :: p i), ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        have hi : Route edge (goal i) d (p i) := by simpa [update] using hp.path i
        rw [current]
        simpa [update] using Route.cons move hi
      · simpa [update, eq] using hp.path j
    · intro j k conflict x hj hk
      by_cases ej : j = i
      · subst j
        have ek : k ≠ i := fun e => irrefl i (e ▸ conflict)
        simp [update, ek] at hj hk
        rcases hj with rfl | old
        · exact later k conflict hk
        · exact hp.separate i k conflict x old hk
      · simp only [update, ite_eq_right ej] at hj
        by_cases ek : k = i
        · subst k
          simp [update] at hk
          rcases hk with rfl | old
          · exact later j (symm j i conflict) hj
          · exact hp.separate j i conflict x hj old
        · simp only [update, ite_eq_right ek] at hk
          exact hp.separate j k conflict x hj hk

def cost (indices : List I) (p : I → List Nat) := (indices.map fun i => (p i).length).sum

theorem shorter (indices : List I) (p : I → List Nat) (i : I) (xs : List Nat) (v : Nat)
    (hi : p i = v :: xs) :
    cost indices (update p i xs) + (if i ∈ indices then 1 else 0) ≤ cost indices p := by
  induction indices with
  | nil => simp [cost]
  | cons j js ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.mem_cons] at *
    by_cases h : j = i
    · subst j
      simp only [update, hi, List.length_cons, true_or, ↓reduceIte] at *
      split at ih <;> omega
    · simp only [update, ite_eq_right h, Ne.symm h, false_or] at *
      omega

theorem complete (indices : List I) (cover : ∀ i, i ∈ indices)
    (select : SelectsFirst pick)
    {t : I → Option Nat} {p : I → List Nat} (hp : Family edge goal apart t p) :
    Run edge goal apart pick t := by
  suffices ∀ fuel, cost indices p ≤ fuel → Run edge goal apart pick t from
    this _ (Nat.le_refl _)
  intro fuel
  induction fuel using Nat.strongRecOn generalizing t p with
  | ind fuel ih =>
    intro bound
    by_cases empty : EmptyTips t
    · exact .finish empty
    obtain ⟨v, current, first⟩ := select t empty
    let i := pick t
    have at_i : t i = some v := current
    have pi := hp.path i
    rw [at_i] at pi
    have reveal : ∃ d xs, p i = v :: xs ∧ Move edge (goal i) v d ∧
        Route edge (goal i) d xs := by
      generalize h : p i = l at pi ⊢
      cases pi with
      | cons mv tail => exact ⟨_, _, rfl, mv, tail⟩
    obtain ⟨d, xs, hi, mv, rest⟩ := reveal
    have head_mem : ∀ {g x ys}, Route edge g (some x) ys → x ∈ ys := by
      intro g x ys route
      cases route with
      | cons => exact List.mem_cons_self
    have free : ∀ j, apart i j → ∀ x, x ∈ p i → t j ≠ some x := by
      intro j conflict x hx eq
      have pj := hp.path j
      rw [eq] at pj
      exact hp.separate i j conflict x hx (head_mem pj)
    refine Run.step (i := i) (d := d) rfl current first ?_ mv ?_ ?_
    · intro j conflict
      exact free j conflict v (by simp [hi])
    · intro j conflict w hw
      rw [hw] at rest
      exact free j conflict w (by rw [hi]; exact List.mem_cons_of_mem _ (head_mem rest))
    · have lt := shorter indices p i xs v hi
      rw [ite_eq_left (cover i)] at lt
      have sub : ∀ j x, x ∈ update p i xs j → x ∈ p j := by
        intro j x h
        by_cases eq : j = i
        · subst j
          rw [hi]
          exact List.mem_cons_of_mem _ (by simpa [update] using h)
        · simpa [update, eq] using h
      have ok : Family edge goal apart (update t i d) (update p i xs) := by
        constructor
        · intro j
          by_cases eq : j = i
          · subst j
            simpa [update] using rest
          · simpa [update, eq] using hp.path j
        · intro j k conflict x hj hk
          exact hp.separate j k conflict x (sub j x hj) (sub k x hk)
      exact ih (cost indices (update p i xs)) (by omega) ok (Nat.le_refl _)

theorem correct (indices : List I) (cover : ∀ i, i ∈ indices)
    (symm : ∀ i j, apart i j → apart j i) (irrefl : ∀ i, ¬apart i i)
    (select : SelectsFirst pick) (t : I → Option Nat) :
    Run edge goal apart pick t ↔ ∃ p, Family edge goal apart t p :=
  ⟨sound symm irrefl, fun ⟨_, hp⟩ => complete indices cover select hp⟩

theorem search_iff_routes (indices : List I) (cover : ∀ i, i ∈ indices)
    (fallback : I) (symm : ∀ i j, apart i j → apart j i) (irrefl : ∀ i, ¬apart i i)
    (t : I → Option Nat) :
    Run edge goal apart (choose indices fallback) t ↔ ∃ p, Family edge goal apart t p :=
  correct indices cover symm irrefl (choose_first indices cover fallback) t

end TipSearch
