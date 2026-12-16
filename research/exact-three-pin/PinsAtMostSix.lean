import Mathlib.Data.Fintype.Basic

namespace PinsAtMostSix

def forbidden : List (Nat × Nat) :=
  [(7,1), (11,2), (14,4), (13,8), (28,16), (19,3), (28,12), (19,19), (28,28)]

def good (x : Fin 32) : Bool :=
  forbidden.all (fun c => !decide ((x.val &&& c.1) = c.2))

def uses (i : Nat) : Nat :=
  (forbidden.filter (fun c => c.1.testBit i)).length

theorem clause_supports : forbidden.all (fun c => (List.range 5).countP (fun i => c.1.testBit i) == 3) = true := by decide

theorem unique_pin_model : ∀ x : Fin 32, good x = true ↔ x = 0 := by decide

theorem degree_profile : (List.range 5).map uses = [5,5,6,6,5] := by decide

end PinsAtMostSix
