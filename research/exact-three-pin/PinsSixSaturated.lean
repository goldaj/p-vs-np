import Lean

namespace PinsSixSaturated

def forbidden : List (Nat × Nat) :=
  [(7,3), (7,7), (11,1), (19,2), (41,32), (26,8), (44,4), (52,16), (52,20), (56,56)]

def good (x : Nat) : Bool :=
  forbidden.all (fun c => !decide ((x &&& c.1) = c.2))

def uses (i : Nat) : Nat :=
  (forbidden.filter (fun c => c.1.testBit i)).length

theorem clause_width :
    forbidden.all (fun c => (List.range 6).countP (fun i => c.1.testBit i) == 3) = true := by decide

theorem only_zero_on_six_bits : (List.range 64).filter good = [0] := by decide

theorem all_degrees_five : (List.range 6).map uses = [5,5,5,5,5,5] := by decide

theorem clause_count : forbidden.length = 10 := by decide

end PinsSixSaturated
