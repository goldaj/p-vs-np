import Mathlib.Tactic.LinearCombination

private def dot (a u : Fin 2 → ℤ) := a 0 * u 0 + a 1 * u 1

-- A scalar killing both coordinates of a nonzero vector vanishes.
private theorem cancel_vec (x : Fin 2 → ℤ) (hx : x ≠ 0) (t : ℤ)
    (h₀ : t * x 0 = 0) (h₁ : t * x 1 = 0) : t = 0 := by
  by_contra ht
  apply hx
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact (mul_eq_zero.mp h₀).resolve_left ht
  · exact (mul_eq_zero.mp h₁).resolve_left ht

-- Two nonzero intermediate vectors propagate the zero cross score.
private theorem step_zero (a b u v : Fin 2 → ℤ)
    (hau : dot a u = 0) (hbu : dot b u = 0) (hbv : dot b v = 0)
    (hu : u ≠ 0) (hb : b ≠ 0) : dot a v = 0 := by
  unfold dot at *
  have det : a 0 * b 1 - a 1 * b 0 = 0 := by
    apply cancel_vec u hu
    · linear_combination b 1 * hau - a 1 * hbu
    · linear_combination a 0 * hbu - b 0 * hau
  apply cancel_vec b hb
  · linear_combination a 0 * hbv - v 1 * det
  · linear_combination a 1 * hbv + v 0 * det

theorem OG.S7f270b39e1984a609522abee22935169 : let V := Fin 2 → ℤ
let s := fun (x y : V) ↦ x 0 * y 0 + x 1 * y 1
∀ a b c d u v w z : V,
s a u = 0 → s b v = 0 → s c w = 0 → s d z = 0 →
s b u = 0 → s c u = 0 → s d v = 0 → s d w = 0 →
s a z ≠ 0 → u ≠ 0 → d ≠ 0 → (b = 0 ∨ v = 0) ∧ (c = 0 ∨ w = 0) := by
  intro V s a b c d u v w z hau hbv hcw hdz hbu hcu hdv hdw haz hu hd
  -- Apply the same two steps regardless of which site changes first.
  have path (p q : V) (hpq : s p q = 0) (hpu : s p u = 0)
      (hdq : s d q = 0) : p = 0 ∨ q = 0 := by
    by_cases hp : p = 0
    · exact Or.inl hp
    right
    by_contra hq
    have haq := step_zero a p u q hau hpu hpq hu hp
    exact haz (step_zero a d q z haq hdq hdz hq hd)
  exact ⟨path b v hbv hbu hdv, path c w hcw hcu hdw⟩
