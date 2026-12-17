import Mathlib.Data.Fintype.BigOperators

/- A parity clause is represented by its forbidden bit vector. The
   lists below retain the original coordinate order and multiplicity. -/
namespace ChargeFrontier

abbrev Pattern := List Bool
abbrev Pins := List (Option Bool)

def bad : Nat → Bool → List Pattern
  | 0, c => if c then [[]] else []
  | n+1, c =>
      (bad n c).map (false :: ·) ++ (bad n (!c)).map (true :: ·)

def shorten : Pins → Pattern → Option Pattern
  | [], [] => some []
  | none :: xs, t :: ts => (shorten xs ts).map (t :: ·)
  | some b :: xs, t :: ts => if b = t then shorten xs ts else none
  | _, _ => none

def adjust : Pins → Bool → Bool
  | [], c => c
  | none :: xs, c => adjust xs c
  | some t :: xs, c => adjust xs (c ^^ t)

def remaining : Pins → Nat
  | [] => 0
  | none :: xs => remaining xs + 1
  | some _ :: xs => remaining xs

lemma flip (p : Pins) (c : Bool) : adjust p (!c) = !(adjust p c) := by
  induction p generalizing c with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none => exact ih c
    | some b =>
      rw [adjust, adjust, show (!c ^^ b) = !(c ^^ b) by cases b <;> cases c <;> rfl]
      exact ih _

lemma pin_one (p : Pins) (w : List Pattern) (b t : Bool) :
    (w.map (t :: ·)).filterMap (shorten (some b :: p)) =
      if b = t then w.filterMap (shorten p) else [] := by
  induction w with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.filterMap_cons, shorten, ih]
    by_cases h : b = t <;> simp [h, List.filterMap_cons]

lemma keep_one (p : Pins) (w : List Pattern) (t : Bool) :
    (w.map (t :: ·)).filterMap (shorten (none :: p)) =
      (w.filterMap (shorten p)).map (t :: ·) := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.filterMap_cons, shorten, ih, List.filterMap_cons]
    cases shorten p a <;> rfl

/-- Literal restriction of the original clauses gives exactly the
    shorter parity list. This includes zero surviving ports. -/
theorem restrict_bad (p : Pins) (c : Bool) :
    (bad p.length c).filterMap (shorten p) =
      bad (remaining p) (adjust p c) := by
  induction p generalizing c with
  | nil => cases c <;> rfl
  | cons a xs ih =>
    rw [List.length_cons, bad, List.filterMap_append]
    cases a with
    | none =>
      rw [keep_one, keep_one, ih, ih, flip, remaining, adjust, bad]
    | some t =>
      rw [pin_one, pin_one, ih, ih, remaining, adjust]
      cases t <;> cases c <;> simp

theorem same_residual (p q : Pins) (c d : Bool)
    (h : remaining p = remaining q) (e : adjust p c = adjust q d) :
    (bad p.length c).filterMap (shorten p) =
      (bad q.length d).filterMap (shorten q) := by
  rw [restrict_bad, restrict_bad, h, e]

/-- Endpoints belong to the same graph charge sum before the edge
    deletion. Giving both the same bit preserves that sum. -/
theorem delete_edge (a b t : Bool) : ((a ^^ t) ^^ (b ^^ t)) = (a ^^ b) := by
  cases a <;> cases b <;> cases t <;> rfl

def parity (x : List Bool) : Bool := x.foldr (· ^^ ·) false

/-- At one least vertex the ordered boundary has s+1 entries. When
    their parity is prescribed, the last s entries suffice. -/
theorem state_bound {s : Nat} {Key : Type} [Fintype Key]
    (first : Key → Bool) (tail : Key → Fin s → Bool)
    (fixed : Bool) (odd : ∀ a, (first a ^^ parity (List.ofFn (tail a))) = fixed)
    (exact_key : ∀ a b, first a = first b → tail a = tail b → a = b) :
    Fintype.card Key ≤ 2^s := by
  have inj : Function.Injective tail := by
    intro a b h
    apply exact_key a b _ h
    have e := (odd a).trans (odd b).symm
    rw [h] at e
    cases ha : first a <;> cases hb : first b <;>
      cases ht : parity (List.ofFn (tail b)) <;> simp_all
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective tail inj

end ChargeFrontier
