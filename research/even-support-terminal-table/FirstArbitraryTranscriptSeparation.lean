import Lean

namespace FirstArbitraryTranscriptSeparation

def asked : List Nat := [0, 0, 1, 2, 3]

def weight (s : Nat) : Nat := (List.range 5).countP (fun i => s.testBit i)

def mismatches (s : Nat) : Nat :=
  asked.countP (fun i => !s.testBit i)

def exactTwo : List Nat :=
  (List.range 32).filter (fun s => decide (weight s = 2 ∧ mismatches s ≤ 2))

def positiveEven : List Nat :=
  (List.range 32).filter (fun s => decide (0 < weight s ∧ weight s % 2 = 0 ∧ mismatches s ≤ 2))

theorem exact_feasible : exactTwo = [3, 5, 9] := by decide
theorem exact_forces_coordinate_zero :
    exactTwo.all (fun s => s.testBit 0) = true := by decide
theorem even_allows_negative_coordinate_zero :
    30 ∈ positiveEven ∧ (30 : Nat).testBit 0 = false := by decide
theorem query_count : asked.length = 5 := by decide

end FirstArbitraryTranscriptSeparation
