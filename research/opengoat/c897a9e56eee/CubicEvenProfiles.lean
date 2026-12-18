import Std
namespace CubicEvenProfiles
abbrev Profile := Nat × Nat × Nat × Nat
def profiles : List Profile :=
  (List.range 10).flatMap fun i => (List.range 10).flatMap fun j =>
  (List.range 10).flatMap fun k => (List.range 10).filterMap fun l =>
    if i ≤ j ∧ j ≤ k ∧ k ≤ l then some (i,j,k,l) else none
def twoSize (i : Nat) : Nat := if i < 6 then 2^i else 0
def tiny (i : Nat) : Bool := i != 5 && i != 9
def admissible (p : Profile) : Bool :=
  let (i,j,k,l) := p
  let s := twoSize i + twoSize j + twoSize k + twoSize l
  let c := ([i,j,k,l].filter tiny).length
  decide (3 ≤ c ∧ 64 ≤ s ∧ s % 2 = 0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem even_profiles :
  profiles.filter admissible =
   [(1,4,4,5),(2,4,4,5),(3,3,4,5),(3,4,4,5),(4,4,4,4),
    (4,4,4,5),(4,4,5,6),(4,4,5,7),(4,4,5,8)] := by decide +kernel

/-- The extra incidence above the support of the symmetric difference. -/
def oddMass (xs : List Nat) : Nat := (xs.map (fun x => x % 2)).sum
theorem oddMass_le (xs : List Nat) : oddMass xs ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change x % 2 + oddMass xs ≤ x + xs.sum
    omega
theorem oddMass_eq_forces_unit (xs : List Nat) (h : oddMass xs = xs.sum) :
    ∀ x ∈ xs, x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change x % 2 + oddMass xs = x + xs.sum at h
    have le := oddMass_le xs
    have hx : x ≤ 1 := by omega
    have he : oddMass xs = xs.sum := by omega
    intro q hq
    cases List.mem_cons.mp hq with
    | inl eq => simpa [eq] using hx
    | inr inc => exact ih he q inc
#print axioms even_profiles
#print axioms oddMass_eq_forces_unit
end CubicEvenProfiles
