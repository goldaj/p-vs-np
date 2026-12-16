import Lean
namespace TriangleCore
def seeds := [3,5,6,12,18,33]
def edgeSets := [11,21,38]
def vertices := List.range 6
def full : Nat := 63
def next (deps : List Nat) (s : Nat) : Nat :=
  vertices.foldl (fun g i =>
    if (deps[i]! &&& s) == deps[i]! then g ||| (1 <<< i) else g) s
def close (deps : List Nat) (s : Nat) : Nat :=
  (List.range 6).foldl (fun g _ => next deps g) s
def initial : List Nat := (List.range 64).filter fun s => edgeSets.all fun z => (s &&& z) != 0
def candidates (vs : List Nat) (ss : List Nat) : List (List Nat) :=
  match vs with
  | [] => [[]]
  | i::is => ss.flatMap fun s =>
    if s.testBit i then [] else (candidates is (ss.filter (· != s))).map (s :: ·)
def instances := candidates vertices seeds
theorem counts : instances.length = 68 ∧ initial.length = 45 := by native_decide
theorem noCandidate : (instances.all fun db => initial.any fun z => close db z != full) = true := by native_decide
end TriangleCore
