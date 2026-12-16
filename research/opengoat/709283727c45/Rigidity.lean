/- Integer representatives for the five-step argument in OpenGoat 709283727c45.
   D i is the residue of the image of i minus i in {0,...,m-1}, extended
   periodically to natural indices. A drop by at most t < m either wraps once
   or does not wrap. The local bounds allow more than the graph requires. -/

namespace SelectorRing

/-- An upper bound for a drop in the displacement, measured modulo m. -/
def Drop (m t before after : Nat) : Prop :=
  ∃ d : Nat, d ≤ t ∧ (after + d = before ∨ after + d = before + m)

/-- The graph gives drops in {0,6} for +3 and {0,3} for -2. The tag forces
    the images of 0 and 3 to be either fixed or exchanged. -/
theorem rigidity (m : Nat) (hm : 21 < m) (D : Nat → Nat)
    (up : ∀ i, Drop m 6 (D i) (D (i + 3)))
    (down : ∀ i, Drop m 3 (D (i + 2)) (D i))
    (tag : D 0 = 0 ∨ (D 0 = 3 ∧ D 3 + 3 = m)) :
    ∀ i, D i = 0 := by
  -- Follow +3, -2, +3, -2, -2. The walk visits i+1, then returns to i.
  have successor (i : Nat) : D (i + 1) = D i := by
    obtain ⟨a, ha, ea⟩ := up i
    obtain ⟨b, hb, eb⟩ := down (i + 1)
    obtain ⟨c, hc, ec⟩ := up (i + 1)
    obtain ⟨d, hd, ed⟩ := down (i + 2)
    obtain ⟨e, he, ee⟩ := down i
    rw [show i + 1 + 2 = i + 3 by omega] at eb
    rw [show i + 1 + 3 = i + 4 by omega] at ec
    rw [show i + 2 + 2 = i + 4 by omega] at ed
    -- Every wrap costs m, while all five drops together cost at most 21.
    omega
  have constant (i : Nat) : D i = D 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (successor i).trans ih
  have base : D 0 = 0 := by
    have := constant 3
    omega
  exact fun i => (constant i).trans base

end SelectorRing
