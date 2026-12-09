/- Core arithmetic for coloring a graph of bandwidth less than k.
   No hub files compiled and no external dependencies. -/
namespace Pilot

theorem residuesDifferOfGapLt {x y k : Nat}
    (hxy : x < y) (hgap : y - x < k) : x % k ≠ y % k := by
  intro heq
  have hx := Nat.mod_add_div x k
  have hy := Nat.mod_add_div y k
  rw [← heq] at hy
  have hdiv : x / k ≤ y / k := Nat.div_le_div_right (Nat.le_of_lt hxy)
  have hdivne : x / k ≠ y / k := by
    intro he
    rw [he] at hx
    omega
  have hs : x / k + 1 ≤ y / k := by omega
  have hmul := Nat.mul_le_mul_left k hs
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem bandColor {n k : Nat}
    (hK : 0 < k) (Adj : Fin n → Fin n → Prop)
    (hgap : ∀ {x y}, Adj x y → x ≠ y ∧
        x.val - y.val < k ∧ y.val - x.val < k) :
    ∃ c : Fin n → Fin k, ∀ {x y}, Adj x y → c x ≠ c y := by
  refine ⟨fun x => ⟨x.val % k, Nat.mod_lt _ hK⟩, ?_⟩
  intro x y he hc
  have hval : x.val % k = y.val % k := congrArg Fin.val hc
  obtain ⟨hn, hxy, hyx⟩ := hgap he
  have hv : x.val ≠ y.val := fun h => hn (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hv with h | h
  · exact residuesDifferOfGapLt h hyx hval
  · exact residuesDifferOfGapLt h hxy hval.symm

#print axioms residuesDifferOfGapLt
#print axioms bandColor
end Pilot
