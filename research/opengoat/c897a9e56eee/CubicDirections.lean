import Std
namespace CubicDirections
abbrev Row := Nat
abbrev Triple := Nat × Nat × Nat
def columns : List Triple :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
    (List.range 6).filterMap fun k => if i < j ∧ j < k then some (i,j,k) else none
def rowOptions (p : Nat) (other : List Nat) : List Row :=
  (List.range 64).filter fun r =>
    r % 2^(p+1) == 2^p && other.all fun q => !(r.testBit q)
def matrices : List Triple :=
  columns.flatMap fun (i,j,k) =>
    (rowOptions i [j,k]).flatMap fun a =>
      (rowOptions j [i,k]).flatMap fun b =>
        (rowOptions k [i,j]).map fun c => (a,b,c)
def minor (a b c i j k : Nat) : Bool :=
  let work (i j k : Nat) := a.testBit i && b.testBit j && c.testBit k
  Bool.xor (Bool.xor (work i j k) (work i k j))
    (Bool.xor (Bool.xor (work j i k) (work j k i))
      (Bool.xor (work k i j) (work k j i)))
def mask (m : Triple) : Nat :=
  (columns.zipIdx).foldl (fun u ((i,j,k),t) =>
    if minor m.1 m.2.1 m.2.2 i j k then u + 2^t else u) 0
def sigs : List Nat := matrices.map mask
def common : Nat → List Nat → List Nat → List Nat
  | f+1, x::xs, y::ys =>
    if x < y then common f xs (y::ys)
    else if y < x then common f (x::xs) ys
    else x :: common f xs ys
  | _, _, _ => []
def merge : Nat → List Nat → List Nat → List Nat
  | f+1, x::xs, y::ys =>
    if x ≤ y then x :: merge f xs (y::ys)
    else y :: merge f (x::xs) ys
  | _, [], y => y
  | _, x, [] => x
  | 0, x, y => x ++ y
def mergePairs : List (List Nat) → List (List Nat)
  | a::b::t => merge (a.length+b.length) a b :: mergePairs t
  | t => t
def ordered (xs : List Nat) : List Nat :=
  ((List.range 11).foldl (fun w _ => mergePairs w) (xs.map fun x => [x])).headD []
#eval common (2 * sigs.length) (ordered sigs) (ordered (sigs.map fun x => x ^^^ 524289))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem signature_intersection :
    common (2 * sigs.length) (ordered sigs)
      (ordered (sigs.map fun x => x ^^^ 524289)) = [1,524288] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem directions_count : matrices.length = 1395 := by decide
#print axioms signature_intersection
#print axioms directions_count
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem zero_block_signature :
    matrices.filter (fun m => mask m == 1) = [(1,2,4)] := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem one_block_signature :
    matrices.filter (fun m => mask m == 524288) = [(8,16,32)] := by decide +kernel
#print axioms zero_block_signature
#print axioms one_block_signature
end CubicDirections
