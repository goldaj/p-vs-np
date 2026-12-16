import Lean

namespace AG25SecondSlot

set_option maxRecDepth 8192

def incidence : Array Nat := #[34636833,35719234,37884036,42213640,
  50872848,69345793,71581730,76022852,83921032,68227344,138938625,
  142643714,151068708,135413832,136578192,276906113,285345026,
  269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def mask30 : Nat := 2^30-1
def zero (r : Nat) : Nat := mask30 ^^^ incidence[r]!
def baseRows : List Nat := (List.range 25).filter
  (fun r => r != 11 && r != 20 && (zero r).testBit 7 && (zero r).testBit 11)
def rows : List (List Nat) := baseRows.flatMap fun i =>
  baseRows.flatMap fun j =>
    if i < j then (baseRows.filter (j < ·)).map fun k => [11,20,i,j,k] else []
def columns (r : List Nat) : Nat := r.foldl (fun x i => x &&& zero i) mask30
def closed (r : List Nat) : Bool :=
  let c := columns r
  (List.range 25).all (fun i => ((c &&& zero i) == c) == r.contains i)
def count (c : Nat) : Nat := (List.range 30).countP (fun i => c.testBit i)

theorem base_rows : baseRows = [0,3,4,5,6,7,9,12,13,16,18,19,22,23] := by decide
theorem already_excluded :
  (zero 11).testBit 15 = false ∧ (zero 20).testBit 24 = false := by decide
theorem triple_count : rows.length = 364 := by decide
set_option maxHeartbeats 6000000 in
theorem maximal_row_sets : rows.all closed = true := by decide
set_option maxHeartbeats 6000000 in
theorem column_histogram :
    [7,8,9,10].map (fun c => rows.countP (fun r => count (columns r) == c))
    = [16,80,214,54] := by decide

end AG25SecondSlot
