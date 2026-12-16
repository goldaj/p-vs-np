import Init

/- A guide tree after restricting assigned pivots and updating leaf
   justifications to clauses of the current formula.
   A leaf stores its component number and the assignments that falsify
   its clause. component v is fixed at this split, before branching. -/
namespace OneComponent

abbrev Trail := List (Nat × Bool)

inductive Tree where
  | leaf (group : Nat) (need : Trail)
  | ask (v : Nat) (low high : Tree)

def nodes : Tree → Nat
  | .leaf _ _ => 1
  | .ask _ l r => 1 + nodes l + nodes r

def falsified (need trail : Trail) : Prop :=
  ∀ a ∈ need, a ∈ trail

variable (component : Nat → Nat)

def view (c : Nat) (t : Trail) : Trail := t.filter (fun a => component a.1 == c)

/-- A tagged leaf can only refer to variables of its own group. -/
def valid : Tree → Trail → Prop
  | .leaf c need, t =>
    (∀ a ∈ need, component a.1 = c) ∧ falsified need t
  | .ask v l r, t =>
    valid l ((v,false)::t) ∧ valid r ((v,true)::t)

/-- Every queried variable and every certified leaf now belongs to c. -/
def localProof (c : Nat) : Tree → Trail → Prop
  | .leaf k need, t => k = c ∧ valid component (.leaf k need) t
  | .ask v l r, t =>
    component v = c ∧ localProof c l ((v,false)::t) ∧ localProof c r ((v,true)::t)

def extract : Tree → Nat × Tree
  | .leaf c need => (c,.leaf c need)
  | .ask v l r =>
    let a := extract l
    if a.1 ≠ component v then a
    else
      let b := extract r
      if b.1 ≠ component v then b
      else (component v, .ask v a.2 b.2)

/-- One visit per retained or inspected node, with no subtree copied. -/
def visits : Tree → Nat
  | .leaf _ _ => 1
  | .ask v l r =>
    1 + visits l + if (extract component l).1 ≠ component v then 0 else visits r

theorem visits_le (g : Tree) : visits component g ≤ nodes g := by
  induction g with
  | leaf => exact Nat.le_refl 1
  | ask v l r hl hr =>
    simp only [visits, nodes]
    split <;> omega

theorem keep {c v : Nat} (h : c = component v) (b : Bool) (t : Trail) :
    view component c ((v,b)::t) = (v,b) :: view component c t := by
  simp [view,h]

theorem ignore {c v : Nat} (h : c ≠ component v) (b : Bool) (t : Trail) :
    view component c ((v,b)::t) = view component c t := by
  simp [view, Ne.symm h]

theorem extract_spec (g : Tree) (t : Trail) (h : valid component g t) :
    localProof component (extract component g).1 (extract component g).2
      (view component (extract component g).1 t) ∧
    nodes (extract component g).2 ≤ nodes g := by
  induction g generalizing t with
  | leaf c need =>
    obtain ⟨ht,hf⟩ := h
    refine ⟨⟨rfl,ht,?_⟩, Nat.le_refl 1⟩
    intro a ha
    exact List.mem_filter.mpr ⟨hf a ha, beq_iff_eq.mpr (ht a ha)⟩
  | ask v l r hl hr =>
    obtain ⟨vl,sl⟩ := hl ((v,false)::t) h.1
    obtain ⟨vr,sr⟩ := hr ((v,true)::t) h.2
    by_cases a : (extract component l).1 = component v
    · by_cases b : (extract component r).1 = component v
      · rw [keep component a, a] at vl
        rw [keep component b, b] at vr
        simp only [extract, a, b, ne_eq, not_true_eq_false, ↓reduceIte, localProof, nodes]
        exact ⟨⟨trivial,vl,vr⟩, by omega⟩
      · rw [ignore component b] at vr
        simp [extract, a, b, nodes]
        exact ⟨vr, by omega⟩
    · rw [ignore component a] at vl
      simp [extract, a, nodes]
      exact ⟨vl, by omega⟩

/-- At the root no variable assignments from outside the chosen
    component are needed. The bound also covers a query to an absent
    variable, which may be given an unused group number. -/
theorem one_component (g : Tree) (h : valid component g []) :
    let a := extract component g
    localProof component a.1 a.2 [] ∧ nodes a.2 ≤ nodes g ∧ visits component g ≤ nodes g := by
  have he := extract_spec component g [] h
  exact ⟨he.1, he.2, visits_le component g⟩

end OneComponent
