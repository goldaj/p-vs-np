import Std

namespace PvsNP
namespace DefectsAreCuts

def selected (cover flip : V → Bool) (v : V) : Bool :=
  Bool.xor (cover v) (flip v)

/-- An edge violates exact cover precisely when both endpoints agree. -/
def violated (cover flip : V → Bool) (e : V × V) : Bool :=
  selected cover flip e.1 == selected cover flip e.2

def crosses (flip : V → Bool) (e : V × V) : Bool :=
  Bool.xor (flip e.1) (flip e.2)

theorem oneEdge (base a b : Bool) :
    ((Bool.xor base a) == (Bool.xor (!base) b)) = Bool.xor a b := by
  cases base <;> cases a <;> cases b <;> rfl

theorem pointwise (cover flip : V → Bool) (e : V × V)
    (hc : cover e.2 = !(cover e.1)) :
    violated cover flip e = crosses flip e := by
  unfold violated selected crosses
  rw [hc]
  exact oneEdge (cover e.1) (flip e.1) (flip e.2)

theorem defects_are_cut (edges : List (V × V)) (cover flip : V → Bool)
    (hcover : ∀ e ∈ edges, cover e.2 = !(cover e.1)) :
    (edges.filter (violated cover flip)).length =
      (edges.filter (crosses flip)).length := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    have hhead := pointwise cover flip e (hcover e (by simp))
    have htail := ih (fun f hf => hcover f (by simp [hf]))
    cases h : crosses flip e <;> simp [List.filter_cons, hhead, h, htail]

#print axioms defects_are_cut
end DefectsAreCuts
end PvsNP
