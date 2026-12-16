import Mathlib.Data.Fintype.Basic

namespace PinsAtMostFive

def forbidden : List (Nat × Nat) :=
  [(88,16), (21,5), (14,14), (112,112), (42,2), (42,10), (49,32), (76,8), (21,1), (98,64), (70,4)]

def good (x : Fin 128) : Bool :=
  forbidden.all (fun c => !decide ((x.val &&& c.1) = c.2))

def uses (i : Nat) : Nat :=
  (forbidden.filter (fun c => c.1.testBit i)).length

theorem clause_supports : forbidden.all (fun c => (List.range 7).countP (fun i => c.1.testBit i) == 3) = true := by decide

theorem unique_pin_model : ∀ x : Fin 128, good x = true ↔ x = 0 := by decide

theorem degree_profile : (List.range 7).map uses = [3,5,5,5,5,5,5] := by decide

theorem bit_zero_can_pad_twice : uses 0 + 2 ≤ 5 := by decide

end PinsAtMostFive

