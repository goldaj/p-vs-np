import Mathlib.Data.Finset.Card

theorem OG.S1a2133470d086caa908c8083983c2c2b : ∀ (X Y Z : Finset (Fin 5)), ¬ Y ⊆ X ∪ Z → ¬ Z ⊆ X ∪ Y → X.card + 2 ≤ (X ∪ Y ∪ Z).card := by
  intro X Y Z hY hZ
  -- Adding Y already enlarges X, even before adding Z.
  have first : X ⊂ X ∪ Y := by
    refine ⟨Finset.subset_union_left, ?_⟩
    intro h
    apply hY
    intro i hi
    exact Finset.mem_union.mpr (Or.inl (h (Finset.mem_union.mpr (Or.inr hi))))
  -- The private column of Z survives that first enlargement.
  have second : X ∪ Y ⊂ X ∪ Y ∪ Z := by
    refine ⟨Finset.subset_union_left, ?_⟩
    intro h
    apply hZ
    intro i hi
    exact h (Finset.mem_union.mpr (Or.inr hi))
  have h₁ := Finset.card_lt_card first
  have h₂ := Finset.card_lt_card second
  omega
