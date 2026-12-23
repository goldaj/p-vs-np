import Mathlib.Data.Nat.Notation

theorem OG.S70aa1c01ff42aa191bb716185fc1f14c : ∀ (m n : ℕ) (F : Fin n → Fin m → Fin m → Prop) (D : Fin m → Prop) (f : Fin m → Fin m → Fin m → Fin m), (∀ x y z, D x → D y → D z → D (f x y z)) → (∀ i a b c x y z, F i a x → F i b y → F i c z → F i (f a b c) (f x y z)) → (∀ a b, f a a b = a ∧ f a b a = a ∧ f b a a = a) → let R := fun x => D x ∧ ∀ i, ∃ a, F i a x; ∀ i a x y z, R x → R y → R z → ((F i a x ∧ F i a y) ∨ (F i a x ∧ F i a z) ∨ (F i a y ∧ F i a z)) → F i a (f x y z) := by
  intro m n F D f _hD closed majority R i a x y z hx hy hz hpair
  -- Supply a support for the remaining coordinate without permuting the inputs.
  rcases hpair with ⟨px, py⟩ | ⟨px, pz⟩ | ⟨py, pz⟩
  · obtain ⟨b, bz⟩ := hz.2 i
    simpa only [(majority a b).1] using closed i a a b x y z px py bz
  · obtain ⟨b, by'⟩ := hy.2 i
    simpa only [(majority a b).2.1] using closed i a b a x y z px by' pz
  · obtain ⟨b, bx⟩ := hx.2 i
    simpa only [(majority a b).2.2] using closed i b a a x y z bx py pz
