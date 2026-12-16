/- Integer budget for the core deletion argument in survey 5d1b61835a6e.
   The packing and probability estimates are proved separately. -/

namespace CoreDeletion

/-- There are enough packed centers. One blocker per incident edge costs
    at most 120 h. The padding can be chosen outside all 2 h centers. -/
theorem budget (n d c packed b : Nat)
    (hd : 50 * d ≤ n) (hc : 9 * n ≤ 10 * c)
    (hpack : n ≤ 2600 * packed) (hb : b ≤ 120 * (d / 121)) :
    let h := d / 121
    let pad := d - h - b
    2 * h ≤ packed ∧ b + pad + h = d ∧ b + pad + 2 * h ≤ c := by
  dsimp
  omega

end CoreDeletion
