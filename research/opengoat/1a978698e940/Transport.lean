import Mathlib.Data.Finset.Card

/- The naming map, rather than a choice of unique root, transports witnesses. -/
namespace LineNames

variable {V E W : Type*}

def Independent (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ adj x y

def Matching (ends : E → W → Prop) (M : Finset E) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ ∃ w, ends a w ∧ ends b w

def Maximum {I : Type*} (P : Finset I → Prop) (S : Finset I) : Prop :=
  P S ∧ ∀ T, P T → T.card ≤ S.card

theorem transport (adj : V → V → Prop) (ends : E → W → Prop) (name : V ≃ E)
    (cert : ∀ x y, x ≠ y → (adj x y ↔ ∃ w, ends (name x) w ∧ ends (name y) w))
    (M : Finset E) (hm : Maximum (Matching ends) M) :
    Maximum (Independent adj) (M.map name.symm.toEmbedding) ∧
    (M.map name.symm.toEmbedding).card = M.card := by
  refine ⟨⟨?_, ?_⟩, Finset.card_map _⟩
  · intro x hx y hy hne hxy
    have mem (z) (hz : z ∈ M.map name.symm.toEmbedding) : name z ∈ M := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      simpa using ha
    exact hm.1 _ (mem x hx) _ (mem y hy) (name.injective.ne hne) ((cert x y hne).mp hxy)
  · intro T ht
    have ok : Matching ends (T.map name.toEmbedding) := by
      intro a ha b hb hab meet
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      have ne : x ≠ y := fun eq => hab (congrArg name eq)
      exact ht x hx y hy ne ((cert x y ne).mpr meet)
    simpa using hm.2 _ ok

end LineNames
