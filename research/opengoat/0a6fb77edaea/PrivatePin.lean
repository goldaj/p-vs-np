import Init

/- A literal (i,b) is satisfied when bit i has value b.
   Every ternary line contributes a positive and a negative clause.
   List order is retained throughout. All clauses start duplicate-free. -/
namespace PrivatePin

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def neg (p : Lit) : Lit := (p.1, !p.2)
def clause (b : Bool) (xs : List Nat) : Clause := xs.map fun k => (k,b)
def line (xs : List Nat) : CNF := [clause true xs, clause false xs]
def extra : Clause := clause true [1,2,4]
def block : CNF :=
  line [1,4,5] ++ line [1,6,7] ++ line [2,4,6] ++ line [2,5,7] ++
    line [3,4,7] ++ line [3,5,6] ++ [extra]

def assign (f : CNF) (p : Lit) : CNF :=
  (f.filter fun c => !(c.contains p)).map fun c => c.erase (neg p)

def units (f : CNF) : CNF := f.filter fun c => c.length == 1
def pures (f : CNF) : List Lit :=
  f.flatten.filter fun p => !(f.flatten.contains (neg p))
def subsumed (f : CNF) : CNF := f.filter fun c =>
  f.any fun d => d.length < c.length && d.all (fun p => c.contains p)

-- Each successor represents one legal local operation.
def moves (f : CNF) : List CNF :=
  (units f).flatten.map (assign f) ++
  (pures f).map (assign f) ++
  (subsumed f).map (fun c => f.erase c)

inductive Terminal : CNF → CNF → Prop
  | stop {f} (h : moves f = []) : Terminal f f
  | step {f g h} (move : g ∈ moves f) (rest : Terminal g h) : Terminal f h

def expected (k : Nat) (b : Bool) : CNF :=
  let short := fun xs => [clause (!b) xs]
  match k with
  | 3 => line [1,4,5] ++ line [1,6,7] ++ line [2,4,6] ++ line [2,5,7] ++
         short [4,7] ++ short [5,6] ++ [extra]
  | 4 => short [1,5] ++ line [1,6,7] ++ short [2,6] ++ line [2,5,7] ++
         short [3,7] ++ line [3,5,6] ++ (if b then [] else [clause true [1,2]])
  | 5 => short [1,4] ++ line [1,6,7] ++ line [2,4,6] ++ short [2,7] ++
         line [3,4,7] ++ short [3,6] ++ (if b then [extra] else [])
  | 6 => line [1,4,5] ++ short [1,7] ++ short [2,4] ++ line [2,5,7] ++
         line [3,4,7] ++ short [3,5] ++ (if b then [extra] else [])
  | 7 => line [1,4,5] ++ short [1,6] ++ line [2,4,6] ++ short [2,5] ++
         short [3,4] ++ line [3,5,6] ++ [extra]
  | _ => []

abbrev InTable (k : Nat) := k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7

def initial (k : Nat) (b : Bool) := assign block (k,b)
def drops (k : Nat) (b : Bool) := (!b && (k == 5 || k == 6))

-- There are no unit or pure steps. Only two rows admit any move at all.
abbrev Checked (k : Nat) (b : Bool) : Prop :=
  let f := initial k b
  let g := expected k b
  units f = [] ∧ pures f = [] ∧ moves g = [] ∧
  (if drops k b then subsumed f = [extra] ∧ moves f = [g]
   else f = g ∧ moves f = [])

theorem table (k : Nat) (b : Bool) (h : InTable k) : Checked k b := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

theorem oneEnd (f g : CNF) (stop : moves g = [])
    (alt : (moves f = [g]) ∨ (f = g ∧ moves f = [])) :
    ∀ z, Terminal f z ↔ z = g := by
  have terminal : Terminal g g := .stop stop
  rcases alt with step | ⟨eq, _⟩
  · have only : ∀ w ∈ moves f, w = g := by simp [step]
    intro z
    constructor
    · intro hz
      cases hz with
      | stop h => rw [step] at h; contradiction
      | step h next =>
        rw [only _ h] at next
        cases next with
        | stop => rfl
        | step h _ => simp [stop] at h
    · rintro rfl
      exact .step (by simp [step]) terminal
  · subst f
    intro z
    constructor
    · intro h
      cases h with
      | stop => rfl
      | step m _ => simp [stop] at m
    · rintro rfl
      exact terminal

theorem uniqueTerminal (k : Nat) (b : Bool) (h : InTable k) (z : CNF) :
    Terminal (initial k b) z ↔ z = expected k b := by
  obtain ⟨_, _, stop, alt⟩ := table k b h
  apply oneEnd _ _ stop _ z
  split at alt
  · exact Or.inl alt.2
  · exact Or.inr alt

end PrivatePin
