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

/- The side map is the binary partition at the current tree node.
   The invariant follows every original edge internal to either side
   from the retained component. No assumption on removed cross edges. -/
namespace TreeBoundary

variable {V : Type}
def Keeps (G : V → V → Prop) (below : V → Prop) (side : V → Bool)
    (A : V → Prop) (F : V → V → Prop) : Prop :=
  ∀ x y, A x → below y → side x = side y → G x y → A y ∧ F x y

theorem keep_step {G F D : V → V → Prop} {below A C : V → Prop} {side : V → Bool}
    (prior : Keeps G below side A F)
    (sub : ∀ x, C x → A x)
    (cut : ∀ x y, A x → A y → side x = side y → F x y → D x y)
    (closed : ∀ x y, C x → D x y → C y) :
    Keeps G below side C D := by
  intro x y hx hy hs he
  obtain ⟨ha,hf⟩ := prior x y (sub x hx) hy hs he
  have hd := cut x y (sub x hx) ha hs hf
  exact ⟨closed x y hx hd,hd⟩

/-- At descent the retained set contains every neighbour within the
    child, and the original edge witnessing adjacency is still there. -/
theorem child {G F : V → V → Prop} {below A : V → Prop} {side : V → Bool}
    (h : Keeps G below side A F) {s : Bool} (one : ∀ x, A x → side x = s)
    (x y : V) (hx : A x) (hy : below y ∧ side y = s) (he : G x y) :
    A y ∧ F x y :=
  h x y hx hy.1 ((one x hx).trans hy.2.symm) he

open ChargeFrontier
variable {Name : Type}
abbrev Column (N : Type) := N × Option Bool
abbrev Clause (N : Type) := List (N × Bool)

def live (p : List (Column Name)) : List Name :=
  p.filterMap (fun x => if x.2.isSome then none else some x.1)

theorem live_length (p : List (Column Name)) :
    (live p).length = remaining (p.map Prod.snd) := by
  induction p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x, o⟩ := a
    cases o <;> simp [live, remaining] at ih ⊢ <;> exact ih

/-- Each row lists literal names and their forbidden bit values. -/
def rows (p : List (Column Name)) (c : Bool) : List (Clause Name) :=
  ((bad (p.map Prod.snd).length c).filterMap (shorten (p.map Prod.snd))).map
    (fun w => (live p).zip w)

theorem literal_rows (p q : List (Column Name)) (c d : Bool)
    (names : live p = live q)
    (bits : adjust (p.map Prod.snd) c = adjust (q.map Prod.snd) d) :
    rows p c = rows q d := by
  have arity := congrArg List.length names
  rw [live_length, live_length] at arity
  unfold rows
  rw [same_residual _ _ c d arity bits, names]

/-- At an internal leaf its sole surviving port is forced to the adjusted
    charge. The unit forbids precisely the opposite value. -/
theorem leaf (p : List (Column Name)) (c : Bool) (x : Name)
    (h : live p = [x]) :
    rows p c = [[(x, !(adjust (p.map Prod.snd) c))]] := by
  have arity := congrArg List.length h
  rw [live_length] at arity
  unfold rows
  rw [restrict_bad, arity, h]
  cases adjust (p.map Prod.snd) c <;> rfl

/-- Assemble the *same* inner blocks and the restricted vertex clauses.
    Any fixed deterministic normalization preserves equality. The
    correspondence of incremental reductions to that normalization
    is a separate local block check. -/
theorem reuse {Result : Type} (reduce : List (Clause Name) → Result)
    (blocks : List (Clause Name)) (vertices : List V)
    (p q : V → List (Column Name)) (c : V → Bool)
    (names : ∀ v, live (p v) = live (q v))
    (bits : ∀ v, adjust ((p v).map Prod.snd) (c v) =
      adjust ((q v).map Prod.snd) (c v)) :
    reduce (blocks ++ vertices.flatMap (fun v => rows (p v) (c v))) =
    reduce (blocks ++ vertices.flatMap (fun v => rows (q v) (c v))) := by
  have e : (fun v => rows (p v) (c v)) = (fun v => rows (q v) (c v)) :=
    funext fun v => literal_rows _ _ _ _ (names v) (bits v)
  rw [e]

/-- b counts external edges, s external endpoints inside the component,
    and m edges crossing between the two children. -/
theorem expansion_bound {b s m k : Nat}
    (front : s ≤ b) (parent : b ≤ k) (sides : b+2*m ≤ 2*k) :
    2^(s-1) * 2^m ≤ 2^(3*k/2) := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end TreeBoundary
