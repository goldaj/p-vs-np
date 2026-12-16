import Init

/- A selector word is a partial assignment. The next index may be chosen
   independently in the two subtrees. In particular there is no global order. -/
namespace SelectorSearch

abbrev Word (I : Type) := I → Option Bool

variable {I : Type}

def Extends (s t : Word I) : Prop :=
  ∀ i b, s i = some b → t i = some b

inductive Trace : Nat → Word I → List (Word I) → Prop
  | leaf (s : Word I) : Trace 0 s [s]
  | split {d : Nat} {s l r : Word I} {xs ys : List (Word I)}
      (i : I) (free : s i = none)
      (left : l i = some false) (right : r i = some true)
      (keepL : Extends s l) (keepR : Extends s r)
      (lo : Trace d l xs) (hi : Trace d r ys) :
      Trace (d+1) s (s :: (xs ++ ys))

variable {n : Nat} {s : Word I} {xs : List (Word I)}

theorem extends_root (t : Trace n s xs) :
    ∀ x ∈ xs, Extends s x := by
  induction t with
  | leaf s =>
    intro x hx
    have := List.mem_singleton.mp hx
    subst x
    exact fun _ _ h => h
  | split i free left right keepL keepR lo hi ihL ihR =>
    intro x hx j b hj
    rcases List.mem_cons.mp hx with h | h
    · exact h.symm ▸ hj
    rcases List.mem_append.mp h with h | h
    · exact ihL x h j b (keepL j b hj)
    · exact ihR x h j b (keepR j b hj)

theorem no_repetition (t : Trace n s xs) : xs.Nodup := by
  induction t with
  | leaf s => simp
  | @split d s l r xs ys i free left right keepL keepR lo hi ihL ihR =>
    have zero (x) (hx : x ∈ xs) : x i = some false :=
      extends_root lo x hx i false left
    have one (y) (hy : y ∈ ys) : y i = some true :=
      extends_root hi y hy i true right
    rw [List.nodup_cons]
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · have impossible := free.symm.trans (zero s h)
        contradiction
      · have impossible := free.symm.trans (one s h)
        contradiction
    · rw [List.Nodup, List.pairwise_append]
      refine ⟨ihL, ihR, ?_⟩
      intro x hx y hy hxy
      subst y
      have impossible := (zero x hx).symm.trans (one x hy)
      contradiction

theorem node_count (t : Trace n s xs) : xs.length + 1 = 2 ^ (n + 1) := by
  induction t with
  | leaf s => rfl
  | @split d s l r xs ys i free left right keepL keepR lo hi ihL ihR =>
    rw [List.length_cons, List.length_append, Nat.pow_succ 2 (d+1)]
    omega

-- Any cache equivalence that reflects the decoded selector word
-- separates the nodes, including across branches with different orders.
theorem distinct_keys {K : Type} (key : Word I → K)
    (decode : ∀ a b, key a = key b → a = b) (t : Trace n s xs) :
    (xs.map key).Nodup ∧ (xs.map key).length + 1 = 2 ^ (n + 1) := by
  constructor
  · have h := no_repetition t
    rw [List.Nodup, List.pairwise_map]
    exact h.imp (fun {a b} hne heq => hne (decode a b heq))
  · rw [List.length_map]
    exact node_count t

theorem smaller_below_frontier (n k size : Nat) (hk : k ≤ n)
    (below : size < 23*n) : size ≠ 24*n - k := by omega

end SelectorSearch
