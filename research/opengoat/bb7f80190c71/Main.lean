import Mathlib.Data.Fintype.Card

theorem OG.S9e5048e35cab52e5db64d70055ec9e49 : ∀ (n : ℕ) (A : Fin (n*n) → Fin (n*n)) (R S B : Finset (Fin (n*n))), S ⊆ R.image A → (((∀ T : Finset (Fin (n*n)), T ⊆ R → T.image A = S → T.card = S.card → ∃ y ∈ T, y ∈ B) ∧ ∀ D : Finset (Fin (n*n)), D ⊆ B → (∀ T : Finset (Fin (n*n)), T ⊆ R → T.image A = S → T.card = S.card → ∃ y ∈ T, y ∈ D) → D = B) ↔ ∃ s ∈ S, B = (R.filter (fun y ↦ A y = s))) := by
  classical
  intro n A R S B support
  let fibre := fun s => R.filter (fun y => A y = s)
  let hits := fun D : Finset (Fin (n*n)) =>
    ∀ T : Finset (Fin (n*n)), T ⊆ R → T.image A = S → T.card = S.card → ∃ y ∈ T, y ∈ D
  have char (D) : hits D ↔ ∃ s ∈ S, fibre s ⊆ D := by
    constructor
    · intro h
      by_contra fail
      have pick (s : S) : ∃ y ∈ R, A y = s.val ∧ y ∉ D := by
        by_contra no
        apply fail
        refine ⟨s, s.property, fun y hy => ?_⟩
        obtain ⟨yr, ye⟩ := Finset.mem_filter.mp hy
        exact Classical.byContradiction fun yd => no ⟨y, yr, ye, yd⟩
      choose f hf he hn using pick
      have inj : Function.Injective f := by
        intro s t eq
        exact Subtype.ext ((he s).symm.trans ((congrArg A eq).trans (he t)))
      let T := Finset.univ.image f
      have sub : T ⊆ R := by
        intro y hy
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
        exact hf s
      have img : T.image A = S := by
        ext s
        constructor
        · intro hs
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          rw [he]
          exact a.property
        · intro hs
          exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ ⟨s, hs⟩), he _⟩
      obtain ⟨y, hy, yd⟩ := h T sub img (by simp [T, Finset.card_image_of_injective _ inj])
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      exact hn s yd
    · rintro ⟨s, hs, sub⟩ T tr eq _
      rw [← eq] at hs
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hs
      exact ⟨y, hy, sub (Finset.mem_filter.mpr ⟨tr hy, he⟩)⟩
  constructor
  · rintro ⟨hit, minimal⟩
    obtain ⟨s, hs, sub⟩ := (char B).mp hit
    exact ⟨s, hs, (minimal _ sub ((char _).mpr ⟨s, hs, Finset.Subset.refl _⟩)).symm⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(char _).mpr ⟨s, hs, Finset.Subset.refl _⟩, ?_⟩
    intro D sub hit
    obtain ⟨t, ht, td⟩ := (char D).mp hit
    obtain ⟨y, yr, ye⟩ := Finset.mem_image.mp (support ht)
    have ys := (Finset.mem_filter.mp (sub (td (Finset.mem_filter.mpr ⟨yr, ye⟩)))).2
    have eq : t = s := ye.symm.trans ys
    rw [eq] at td
    exact Finset.Subset.antisymm sub td
