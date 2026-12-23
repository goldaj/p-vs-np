import Init

/- A check of the raw seven-box counterexample, independent of the search.
   Masks use bit i for index i. Lists of column masks encode the common
   zero columns, checked in both directions below. -/
namespace CrossWitness

def table : List Nat := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def z (i j : Nat) : Bool := !((table.getD i 0).testBit j)
abbrev Box := Nat × Nat
def hit (b : Box) (i j : Nat) := b.1.testBit i && b.2.testBit j
def first : Box := (8396899, 294130068)
def second : Box := (663584, 596186530)
def boxes : List Box :=
  [(20349363,138412288), (15467224,134350849), (16850944,107852421),
   (65572,681429112), (16926726,84435209), (5372457,4720640), (16781572,272385859)]

def closed (b : Box) : Bool :=
  ((List.range 25).all fun i =>
   b.1.testBit i == (List.range 30).all fun j => !b.2.testBit j || z i j) &&
  ((List.range 30).all fun j =>
   b.2.testBit j == (List.range 25).all fun i => !b.1.testBit i || z i j)

def cells (i : Nat) := (List.range 30).filter fun j =>
  z i j && !hit first i j && !hit second i j && (!z i 17 || !z 10 j)

def area (b : Box) :=
  ((List.range 25).filter b.1.testBit).length * ((List.range 30).filter b.2.testBit).length

theorem admissible : z 10 17 = true ∧ z 10 7 = true ∧ z 11 17 = true ∧
    z 8 7 = false := by decide
theorem sizes : boxes.length = 7 ∧ (boxes.map area).sum = 292 := by decide
theorem rectangles : (first :: second :: boxes).all closed = true := by decide
theorem count : ((List.range 25).map fun i => (cells i).length).sum = 173 := by decide
theorem covered : ((List.range 25).all fun i =>
    (cells i).all fun j => boxes.any fun b => hit b i j) = true := by decide

end CrossWitness
