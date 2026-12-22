import Mathlib.Data.List.Basic

namespace ProjectedReversal

/-- Count retained entries, skipping rejected ones without consuming a cut. -/
theorem split (p : Nat → Bool) (x : List Nat) (k : Nat)
    (h : k ≤ (x.filter p).length) :
    ∃ j ≤ x.length, (x.take j).filter p = (x.filter p).take k ∧
      (x.drop j).filter p = (x.filter p).drop k := by
  induction x generalizing k with
  | nil =>
    have : k = 0 := by simpa using h
    subst k
    exact ⟨0, by simp⟩
  | cons a x ih =>
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      by_cases ha : p a = true
      · have hk : k ≤ (x.filter p).length := by simpa [ha] using h
        obtain ⟨j, hj, h₁, h₂⟩ := ih k hk
        exact ⟨j + 1, Nat.succ_le_succ hj, by simp [ha, h₁], by simp [ha, h₂]⟩
      · have hk : k + 1 ≤ (x.filter p).length := by simpa [ha] using h
        obtain ⟨j, hj, h₁, h₂⟩ := ih (k + 1) hk
        exact ⟨j + 1, Nat.succ_le_succ hj, by simpa [ha] using h₁, by simpa [ha] using h₂⟩

end ProjectedReversal

theorem OG.Sfa1306ed68af3ad9a55c03dcfe05ddb3 : let f := fun (m : List Nat) (j : Nat) ↦ (m.take j).reverse ++ m.drop j; ∀ (p : Nat → Bool) (x ks : List Nat), (∀ k ∈ ks, k ≤ (x.filter p).length) → ∃ js : List Nat, js.length = ks.length ∧ (∀ j ∈ js, j ≤ x.length) ∧ (js.foldl f x).filter p = ks.foldl f (x.filter p) := by
  intro f p x ks
  have length_flip (y : List Nat) (j : Nat) : (f y j).length = y.length := by
    simpa only [f, List.length_append, List.length_reverse] using
      congrArg List.length (List.take_append_drop j y)
  induction ks generalizing x with
  | nil => exact fun _ => ⟨[], rfl, by simp, rfl⟩
  | cons k ks ih =>
    intro h
    obtain ⟨j, hj, ht, hd⟩ := ProjectedReversal.split p x k (h k (by simp))
    -- Pick the cut on the current word, so the projection commutes at this step.
    have step : (f x j).filter p = f (x.filter p) k := by
      simp only [f, List.filter_append, List.filter_reverse, ht, hd]
    have tail : ∀ i ∈ ks, i ≤ ((f x j).filter p).length := by
      rw [step, length_flip]
      exact fun i hi => h i (List.mem_cons_of_mem k hi)
    obtain ⟨js, hlen, hlegal, hend⟩ := ih (f x j) tail
    refine ⟨j :: js, by simp [hlen], ?_, ?_⟩
    · rw [length_flip] at hlegal
      exact fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hj) (hlegal i)
    · rw [step] at hend
      exact hend
