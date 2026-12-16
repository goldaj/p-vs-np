/- Two local checks supporting the selector-first analysis.
   No project files or external axioms are required. -/

namespace SelectorPrefix

/-- Each pair (v,b) in a clause says that variable v taking value b
    satisfies that literal. A partial assignment is a restriction of val. -/
def Autarky {V : Type} (F : List (List (V × Bool))) (domain : V → Prop)
    (val : V → Bool) : Prop :=
  ∀ c ∈ F, (∃ t ∈ c, domain t.1) → ∃ t ∈ c, domain t.1 ∧ val t.1 = t.2

/-- Paired coverage rules out even a nonempty restriction of a constant
    assignment. This covers the majority choice whenever it is constant. -/
theorem no_constant {V : Type} (F : List (List (V × Bool)))
    (coverage : ∀ (v : V) (b : Bool), ∃ c ∈ F, (v, b) ∈ c ∧ ∀ t ∈ c, t.2 = b)
    (domain : V → Prop) (val : V → Bool) (b : Bool)
    (constant : ∀ x, val x = b) (auto : Autarky F domain val) :
    ∀ x, ¬ domain x := by
  intro x hx
  obtain ⟨c, hc, hmem, all⟩ := coverage x (!b)
  obtain ⟨t, ht, _, hv⟩ := auto c hc ⟨(x, !b), hmem, hx⟩
  rw [constant, all t ht] at hv
  cases b <;> contradiction

/-- Once a block forces its three exposed vertices equal, the joins force
    a change on each step. This cannot close an odd cycle. -/
theorem odd_cycle (n : Nat) (odd : n % 2 = 1) (x : Nat → Bool)
    (close : x n = x 0) (step : ∀ i, i < n → x (i+1) ≠ x i) : False := by
  have invariant (i : Nat) (hi : i ≤ n) :
      x i = if i % 2 = 0 then x 0 else !(x 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have change : x (i+1) = !(x i) := by
        have h := step i hi
        cases e : x i <;> cases f : x (i+1) <;> simp_all
      rw [change, ih (by omega)]
      by_cases even : i % 2 = 0
      · rw [ite_eq_left even, ite_eq_right (show (i+1) % 2 ≠ 0 by omega)]
      · rw [ite_eq_right even, ite_eq_left (show (i+1) % 2 = 0 by omega), Bool.not_not]
  have h := invariant n (Nat.le_refl n)
  rw [ite_eq_right (show n % 2 ≠ 0 by omega), close] at h
  cases e : x 0 <;> simp [e] at h

end SelectorPrefix
