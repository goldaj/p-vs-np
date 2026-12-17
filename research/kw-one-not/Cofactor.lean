import Std

def hybrid {n : Nat} (pick a x : Fin n → Bool) : Fin n → Bool :=
  fun i => if pick i then a i else x i

theorem monotoneCofactorDecomposition {n : Nat}
    (f : (Fin n → Bool) → Bool) (pick x : Fin n → Bool)
    (mono : ∀ a b, (∀ i, a i = true → b i = true) → f a = true → f b = true) :
    f x = true ↔ ∃ a : Fin n → Bool,
      (∀ i, pick i = true → a i = true → x i = true) ∧ f (hybrid pick a x) = true := by
  constructor
  · intro hx
    refine ⟨x, ?_, ?_⟩
    · intro i hp hi
      exact hi
    · have h : hybrid pick x x = x := by
        funext i
        simp [hybrid]
      rw [h]
      exact hx
  · rintro ⟨a, lower, ha⟩
    apply mono (hybrid pick a x) x _ ha
    intro i hi
    by_cases h : pick i = true
    · apply lower i h
      simpa [hybrid, h] using hi
    · simpa [hybrid, h] using hi

#print axioms monotoneCofactorDecomposition
