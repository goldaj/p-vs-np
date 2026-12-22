import Mathlib.Tactic.Ring

namespace Plane57

/-- A linear form killing (x,y) satisfies a determinant identity at any two points.
Cross-multiplication avoids a primitive-vector hypothesis. -/
theorem transport {x y p q : ℤ} (hz : p*x + q*y = 0) (i j u v : ℤ) :
    (x*v - y*u) * (p*i + q*j) = (x*j - y*i) * (p*u + q*v) := by
  calc
    _ = (x*j - y*i) * (p*u + q*v) + (i*v - j*u) * (p*x + q*y) := by ring
    _ = _ := by rw [hz, mul_zero, add_zero]

theorem onLine {x y i j p q : ℤ} (hne : x ≠ 0 ∨ y ≠ 0)
    (hij : x*j - y*i = 0) (hz : p*x + q*y = 0) : p*i + q*j = 0 := by
  obtain ⟨u, v, h⟩ : ∃ u v : ℤ, x*v - y*u ≠ 0 := by
    rcases hne with hx | hy
    · exact ⟨0, 1, by simpa using hx⟩
    · exact ⟨1, 0, by simpa using hy⟩
  apply mul_left_cancel₀ h
  rw [transport hz, hij, zero_mul, mul_zero]

end Plane57

theorem OG.S0453db836ab644dc45fb016e57f87077 : ∀ B C : ℤ → ℤ → ℤ, (∃ p q r s : ℤ, ∀ i j, B i j = p*i+q*j ∧ C i j = r*i+s*j) →
∀ x y, (x ≠ 0 ∨ y ≠ 0) → B x y = 0 → C x y = 0 →
∀ X Y : ℤ → ℤ → ℤ → ℤ, (∀ t, ∃ p q r s : ℤ, ∀ i j, X t i j = p*i+q*j ∧ Y t i j = r*i+s*j) →
∀ (Q : ℤ → ℤ → ℤ) (a b c : ℤ), (∀ i j, Q i j = a*i*i+b*i*j+c*j*j) →
let D := fun i j ↦ Q (B i j) (C i j) = 0
(∀ t, D (X t x y) (Y t x y)) → ∃ P : ℤ → ℤ → Prop, P x y ∧ ∀ i j, P i j → D i j ∧ ∀ t, P (X t i j) (Y t i j) := by
  intro B C hBC x y hne hB hC X Y hXY Q a b c hQ D hpass
  obtain ⟨p, q, r, s, h⟩ := hBC
  rw [(h x y).1] at hB
  rw [(h x y).2] at hC
  by_cases stable : ∀ t, x * Y t x y - y * X t x y = 0
  · -- Every letter preserves the start line. Both blank coordinates vanish there.
    refine ⟨fun i j => x*j - y*i = 0, by ring, ?_⟩
    intro i j hij
    change x*j - y*i = 0 at hij
    constructor
    · change Q (B i j) (C i j) = 0
      rw [(h i j).1, (h i j).2, Plane57.onLine hne hij hB, Plane57.onLine hne hij hC]
      simp [hQ]
    · intro t
      obtain ⟨e, f, g, l, ht⟩ := hXY t
      have form (u v : ℤ) :
          x * Y t u v - y * X t u v = (x*g - y*e)*u + (x*l - y*f)*v := by
        rw [(ht u v).1, (ht u v).2]
        ring
      rw [form]
      exact Plane57.onLine hne hij ((form x y).symm.trans (stable t))
  · -- One image outside the line forces the composite Q(B,C) to vanish everywhere.
    obtain ⟨t, ht⟩ := not_forall.mp stable
    let u := X t x y
    let v := Y t x y
    change x*v - y*u ≠ 0 at ht
    have pass : Q (p*u + q*v) (r*u + s*v) = 0 := by
      rw [← (h u v).1, ← (h u v).2]
      exact hpass t
    have scale (d m n : ℤ) : Q (d*m) (d*n) = d^2 * Q m n := by
      rw [hQ, hQ m n]
      ring
    refine ⟨fun _ _ => True, trivial, fun i j _ => ⟨?_, fun _ => trivial⟩⟩
    change Q (B i j) (C i j) = 0
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    rw [(h i j).1, (h i j).2, ← scale, Plane57.transport hB,
      Plane57.transport hC, scale, pass, mul_zero, mul_zero]
