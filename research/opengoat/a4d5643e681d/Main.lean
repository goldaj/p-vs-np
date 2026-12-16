import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

theorem OG.Sdb49422a4b5ad29167299e7486a1e34a : ∀ (n : ℕ) (r : Fin n → Bool → Fin n → Bool → Prop) , (∀ i a, r i a i a) → (∀ i a j b k d, r i a j b → r j b k d → r i a k d) → ∃ p : Fin n → Bool → ℕ, (∀ i a j b, r i a j b → p i a ≤ p j b) ∧ (∀ i a j b, r i a j b → ¬ r j b i a → p i a + 1 ≤ p j b) := by
  intro n r refl trans
  classical
  -- Reachability from a literal makes every predecessor reach the target.
  let pred (i : Fin n) (a : Bool) :=
    Finset.univ.filter (fun v : Fin n × Bool => r v.1 v.2 i a)
  have incl (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (edge : r i a j b) :
      pred i a ⊆ pred j b := by
    intro v hv
    obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hu, trans v.1 v.2 i a j b hr edge⟩
  refine ⟨fun i a => (pred i a).card, ?_, ?_⟩
  · intro i a j b edge
    exact Finset.card_le_card (incl i a j b edge)
  · intro i a j b edge noReturn
    -- The target belongs to its own predecessor set and cannot reach the source.
    have self : (j, b) ∈ pred j b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, refl j b⟩
    have proper : pred i a ⊂ pred j b := by
      refine ⟨incl i a j b edge, ?_⟩
      intro reverse
      exact noReturn (Finset.mem_filter.mp (reverse self)).2
    exact Finset.card_lt_card proper
