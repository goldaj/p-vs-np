/- A finite certificate for the 18-vertex core. Vertices are indexed by
   insertion time. Colours A, B and C have codes 0, 1 and 2. -/
namespace SixBases

abbrev Step := Nat × Nat × Nat

def colours : List Nat := [0,0,1,2,2,2,1,1,1,0,0,2,1,2,0,2,1,0]
def labels : List Int := [1,0,0,-1,-1,-1,1,1,1,0,0,-1,0,0,-1,1,-1,1]
def steps : List Step := [
  (3,0,2), (4,0,2), (5,0,2), (6,1,3), (7,1,3), (8,1,3),
  (9,4,6), (10,4,6), (11,7,9), (12,0,11), (13,10,12),
  (14,7,13), (15,2,14), (16,1,15), (17,13,16)]

def colour (v : Nat) := colours[v]?.getD 3
def label (v : Nat) := labels[v]?.getD 0

def balanced : Bool :=
  colours.length == 18 && labels.length == 18 &&
  colours.take 3 == [0,0,1] && labels.take 3 == [1,0,0] &&
  (List.range 3).all (fun c => colours.count c == 6)

def charged : Bool :=
  steps.map Prod.fst == (List.range 15).map (· + 3) &&
  steps.all fun (t, i, j) =>
    i < j && j < t && colour t != colour i && colour i != colour j &&
    colour j != colour t && label t == -(label i + label j)

def touches (s : Step) (v : Nat) : Bool :=
  s.1 == v || s.2.1 == v || s.2.2 == v

def edge (i j : Nat) : Bool := steps.any fun s => touches s i && touches s j

-- Count each possible triangle at its last vertex t, in the final graph.
def noExtra : Bool :=
  (List.range 18).all fun t =>
    (List.range t).all fun j =>
      (List.range j).all fun i =>
        !(edge j t && edge i t && edge i j) || steps.contains (t, i, j)

def uniqueTipEdges : Bool :=
  steps.all fun (t, i, j) =>
    steps.all fun s =>
      s.1 == t || !(touches s t && (touches s i || touches s j))

-- Each selected step supplies a previously used base. The ordering is
-- A0, A1, B0, B1, C0, C1, where the second symbol is the requested bit.
def selected : List Step :=
  [(9,4,6), (17,13,16), (12,0,11), (6,1,3), (13,10,12), (15,2,14)]

def sixOutputs : Bool :=
  selected.all (fun s => steps.contains s) &&
  selected.map (fun s => (colour s.1, label s.1)) ==
    [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1)] &&
  (selected.flatMap fun (_, i, j) => [i,j]).eraseDups.length == 12

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem core_labels : balanced && charged := by decide
theorem all_triangles : noExtra = true := by decide
theorem shared_edge_rule : uniqueTipEdges = true := by decide
theorem disjoint_bases : sixOutputs = true := by decide

end SixBases
