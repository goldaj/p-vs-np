import Std

namespace PvsNP
namespace TerminalPruning

inductive Tree (V C : Type) where
  | leaf : C → Tree V C
  | query : V → Tree V C → Tree V C → Tree V C

def leaves : Tree V C → Nat
  | .leaf _ => 1
  | .query _ p q => leaves p + leaves q

def run (x : V → Bool) : Tree V C → C
  | .leaf c => c
  | .query v p q => if x v then run x q else run x p

def relabel (f : C → D) : Tree V C → Tree V D
  | .leaf c => .leaf (f c)
  | .query v p q => .query v (relabel f p) (relabel f q)

theorem relabel_cost (f : C → D) (t : Tree V C) :
    leaves (relabel f t) = leaves t := by
  induction t with
  | leaf c => rfl
  | query v p q ih ih' => simp [relabel, leaves, ih, ih']

theorem relabel_run (f : C → D) (x : V → Bool) (t : Tree V C) :
    run x (relabel f t) = f (run x t) := by
  induction t with
  | leaf c => rfl
  | query v p q ih ih' =>
    cases h : x v <;> simp [h, relabel, run, ih, ih']

def Literal (V : Type) := V × Bool
def FalseClause (x : V → Bool) (c : List (Literal V)) : Prop :=
  ∀ l ∈ c, x l.1 ≠ l.2

theorem subset_false (x : V → Bool) (a b : List (Literal V))
    (hsub : ∀ l ∈ a, l ∈ b) (hf : FalseClause x b) : FalseClause x a :=
  fun l hl => hf l (hsub l hl)

/-- Replacing each terminal label by a retained subclause preserves
the validity and exact cost of the same search tree. -/
theorem subsumption_preserves
    (source keep : List (Literal V) → Prop)
    (f : List (Literal V) → List (Literal V))
    (hkeep : ∀ c, source c → keep (f c))
    (hsub : ∀ c, source c → ∀ l, l ∈ f c → l ∈ c)
    (t : Tree V (List (Literal V)))
    (hs : ∀ x, source (run x t) ∧ FalseClause x (run x t)) :
    ∃ t' : Tree V (List (Literal V)),
      leaves t' = leaves t ∧ ∀ x, keep (run x t') ∧ FalseClause x (run x t') := by
  refine ⟨relabel f t, relabel_cost f t, ?_⟩
  intro x
  rw [relabel_run]
  obtain ⟨hc, hf⟩ := hs x
  exact ⟨hkeep _ hc, subset_false x _ _ (hsub _ hc) hf⟩

/-- Cost spectra agree if retained clauses are original clauses and every
original clause has a selected retained subclause. -/
theorem subsumption_cost_spectrum
    (source keep : List (Literal V) → Prop)
    (f : List (Literal V) → List (Literal V))
    (hkeep : ∀ c, source c → keep (f c))
    (hsub : ∀ c, source c → ∀ l, l ∈ f c → l ∈ c)
    (hin : ∀ c, keep c → source c) (n : Nat) :
    (∃ t : Tree V (List (Literal V)), leaves t = n ∧
        ∀ x, source (run x t) ∧ FalseClause x (run x t)) ↔
    (∃ t : Tree V (List (Literal V)), leaves t = n ∧
        ∀ x, keep (run x t) ∧ FalseClause x (run x t)) := by
  constructor
  · intro h
    obtain ⟨t, hcost, hs⟩ := h
    obtain ⟨t', hc, hv⟩ := subsumption_preserves source keep f hkeep hsub t hs
    exact ⟨t', hc.trans hcost, hv⟩
  · intro h
    obtain ⟨t, hcost, hs⟩ := h
    exact ⟨t, hcost, fun x => ⟨hin _ (hs x).1, (hs x).2⟩⟩

#print axioms subsumption_cost_spectrum
#print axioms relabel_cost
#print axioms relabel_run
#print axioms subsumption_preserves
end TerminalPruning
end PvsNP
