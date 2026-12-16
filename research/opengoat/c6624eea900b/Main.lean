import Mathlib.Data.Nat.Notation

theorem OG.S934f366a467722a2045fff1e6334aebc : let bp := fun (l : List ℕ) ↦ (l.zip l.tail).countP (fun p ↦ p.2 != p.1 + 1); ∀ (a b : List ℕ) (x y : ℕ), bp (a ++ [x] ++ (y :: b)) = bp (a ++ [x]) + bp (y :: b) + (if x + 1 = y then 0 else 1) := by
  intro bp a b x y
  -- Adding a head creates exactly one candidate breakpoint.
  have step (r s : ℕ) (u : List ℕ) :
      bp (r :: s :: u) = bp (s :: u) + (if r + 1 = s then 0 else 1) := by
    by_cases h : r + 1 = s
    · simp [bp, h]
    · have h' : s ≠ r + 1 := Ne.symm h
      simp [bp, h, h']
  induction a with
  | nil =>
    change bp (x :: y :: b) = bp [x] + bp (y :: b) + _
    have hz : bp [x] = 0 := by simp [bp]
    rw [step, hz, Nat.zero_add]
  | cons r a ih =>
    -- The left segment still contains x, so its first edge is internal.
    obtain ⟨s, u, hs⟩ : ∃ s u, a ++ [x] = s :: u := by
      cases a with
      | nil => exact ⟨x, [], rfl⟩
      | cons s t => exact ⟨s, t ++ [x], rfl⟩
    rw [hs, List.cons_append] at ih
    simp only [List.cons_append, hs]
    rw [step, step r s u, ih]
    omega
