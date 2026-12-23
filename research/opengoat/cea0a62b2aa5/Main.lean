import PEqualNP.Defs.CircuitLowerBounds
import Mathlib.Data.Nat.Size

open PEqualNP.CircuitLowerBounds

-- Each bit contributes two cells, followed by one fixed terminator per number.
private theorem codeLenMono {x y : ℕ} (h : x ≤ y) :
    (encodeNat x).length ≤ (encodeNat y).length := by
  have pairs (l : List Bool) :
      (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
      omega
  simp only [encodeNat, List.length_append, pairs, Nat.size_eq_bits_len]
  have := Nat.size_le_size h
  omega

-- Measuring the cursor from the right eliminates the whole changed prefix.
private theorem suffixDrop (u r : List Bool) (k : ℕ) (fits : k ≤ r.length) :
    (u ++ r).drop ((u ++ r).length - k) = r.drop (r.length - k) := by
  rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show u.length + r.length - k - u.length = r.length - k by omega]

theorem OG.Sc24ffd69423507d90279b65cf928ecdf : ∀ (n p : ℕ) (t : ℕ → List Bool) (x y : ℕ → ℕ), let e := PEqualNP.CircuitLowerBounds.encodeNat; p ≤ (t 0).length → (∀ i < n, x i ≤ y i ∧ ∃ l r : List Bool, t i = l ++ e (x i) ++ r ∧ t (i+1) = l ++ e (y i) ++ r ∧ (t 0).length - p ≤ r.length) → (t n).drop (p + ∑ i ∈ Finset.range n, ((e (y i)).length - (e (x i)).length)) = (t 0).drop p := by
  intro n p t x y e hp steps
  let unread := (t 0).length - p
  let growth := fun i => (e (y i)).length - (e (x i)).length
  -- Track the tape length and the last 'unread' bits separately.
  suffices inv : (t n).length = (t 0).length + ∑ i ∈ Finset.range n, growth i ∧
      (t n).drop ((t n).length - unread) = (t 0).drop p by
    have pos : (t n).length - unread = p + ∑ i ∈ Finset.range n, growth i := by
      have len := inv.1
      unfold unread
      omega
    exact pos ▸ inv.2
  induction n with
  | zero =>
    have pos : (t 0).length - unread = p := by unfold unread; omega
    simp [pos]
  | succ n ih =>
    obtain ⟨len, tail⟩ := ih (fun i hi => steps i (by omega))
    obtain ⟨xy, l, r, old, new, fits⟩ := steps n (by omega)
    constructor
    · have h : (e (x n)).length ≤ (e (y n)).length := codeLenMono xy
      rw [old, List.length_append, List.length_append] at len
      rw [new, List.length_append, List.length_append, Finset.sum_range_succ]
      change _ = _ + ((∑ i ∈ Finset.range n, growth i) +
        ((e (y n)).length - (e (x n)).length))
      omega
    · rw [← tail, old, new, suffixDrop _ r unread fits, suffixDrop _ r unread fits]
