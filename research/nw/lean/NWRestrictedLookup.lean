/- A truth-table lookup on k live bits can be represented with at most
   5 * 2^k gates: one constant per leaf with a four-gate mux per branch.
   This is abstract gate accounting, not an OpenGoat circuit compiler. -/
namespace Pilot

inductive Lookup where
  | leaf : Bool → Lookup
  | branch : Lookup → Lookup → Lookup

def buildLookup : Nat → (List Bool → Bool) → Lookup
  | 0, f => .leaf (f [])
  | k + 1, f =>
    .branch (buildLookup k (fun x => f (false :: x)))
      (buildLookup k (fun x => f (true :: x)))

def evalLookup : Lookup → List Bool → Bool
  | .leaf b, _ => b
  | .branch _ _, [] => false
  | .branch a _, false :: xs => evalLookup a xs
  | .branch _ b, true :: xs => evalLookup b xs

def gates : Lookup → Nat
  | .leaf _ => 1
  | .branch a b => gates a + gates b + 4

theorem packedMux (selector a b : Bool) :
    ((selector && b) || ((!selector) && a)) = (if selector then b else a) := by
  cases selector <;> cases a <;> cases b <;> decide

theorem lookupCompiles (k : Nat) (f : List Bool → Bool) (x : List Bool)
    (hx : x.length = k) : evalLookup (buildLookup k f) x = f x := by
  induction k generalizing f x with
  | zero =>
    cases x with
    | nil => rfl
    | cons b xs => simp at hx
  | succ k ih =>
    cases x with
    | nil => simp at hx
    | cons b xs =>
      have hlen : xs.length = k := by simpa using hx
      cases b
      · exact ih (fun y => f (false :: y)) xs hlen
      · exact ih (fun y => f (true :: y)) xs hlen

theorem lookupExactAccounting (k : Nat) (f : List Bool → Bool) :
    gates (buildLookup k f) + 4 = 5 * 2 ^ k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h0 := ih (fun xs => f (false :: xs))
    have h1 := ih (fun xs => f (true :: xs))
    change gates (buildLookup k (fun xs => f (false :: xs))) +
      gates (buildLookup k (fun xs => f (true :: xs))) + 4 + 4 = 5 * 2 ^ (k + 1)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    omega

#print axioms packedMux
#print axioms lookupCompiles
#print axioms lookupExactAccounting
end Pilot
