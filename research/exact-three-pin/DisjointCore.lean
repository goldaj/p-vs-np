import Lean
namespace DisjointCore
def vs := List.range 9
def seeds := ([0,1,2].flatMap fun i => [3,4,5].flatMap fun j =>
  [6,7,8].map fun k => (1 <<< i) ||| (1 <<< j) ||| (1 <<< k))
def subset (a b : Nat) : Bool := (a &&& b) == a
def allSeeds := (1 <<< 27) - 1
def lines : List (Nat × Nat × List Nat) := vs.flatMap fun i => vs.flatMap fun j =>
  if i < j && i / 3 != j / 3 then
    let mask := (1 <<< i) ||| (1 <<< j)
    let cover := (List.range 27).foldl (fun u k =>
      if subset mask seeds[k]! then u ||| (1 <<< k) else u) 0
    [(mask,cover,vs.filter fun v => v != i && v != j && (v / 3 == i / 3 || v / 3 == j / 3))]
  else []
def tiles (fuel covered : Nat) : List (List (Nat × Nat × List Nat)) :=
  match fuel with
  | 0 => if covered == allSeeds then [[]] else []
  | k+1 =>
    match (List.range 27).find? (fun i => !covered.testBit i) with
    | none => []
    | some i => lines.flatMap fun a =>
      if a.2.1.testBit i && (a.2.1 &&& covered) == 0 then
        (tiles k (covered ||| a.2.1)).map (a :: ·)
      else []
def assignments (L : List (Nat × Nat × List Nat)) (used : Nat) : List (List (Nat × Nat)) :=
  match L with
  | [] => [[]]
  | (mask,_,owners)::ls => owners.flatMap fun v =>
    if used.testBit v then [] else (assignments ls (used ||| (1 <<< v))).map ((v,mask) :: ·)
def close (deps : List (Nat × Nat)) (s : Nat) : Nat :=
  vs.foldl (fun z _ => deps.foldl (fun g (v,a) => if subset a g then g ||| (1 <<< v) else g) z) s
def allDeps := (tiles 9 0).flatMap (fun x => assignments x 0)
theorem counts : (tiles 9 0).length = 21 ∧ allDeps.length = 2592 := by native_decide
theorem noCandidate : (allDeps.all fun d => seeds.any fun s => close d s != 511) = true := by native_decide
end DisjointCore
