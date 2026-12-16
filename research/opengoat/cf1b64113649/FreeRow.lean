import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A deletion lemma for common-column rectangles, and single-test
   witnesses for an integral nonnegative price cap. -/
namespace FreeRow

open Finset
open scoped Classical
noncomputable section

section Rectangle

variable {I J : Type} [DecidableEq I] [Fintype J]
variable (ok : I → J → Prop) (p : I)

def cols (s : Finset I) : Finset J := univ.filter fun j => ∀ i ∈ s, ok i j

def Closed (s : Finset I) : Prop :=
  ∀ i : I, cols ok s ⊆ cols ok {i} → i ∈ s

def kept (s : Finset I) : Finset (I × J) := s.erase p ×ˢ cols ok s

omit [DecidableEq I] in
lemma reverse_cols {s t : Finset I} (h : s ⊆ t) : cols ok t ⊆ cols ok s := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hj).2 i (h hi)⟩

omit [DecidableEq I] in
lemma reverse_closed {s t : Finset I} (hs : Closed ok s)
    (h : cols ok s ⊆ cols ok t) : t ⊆ s := by
  intro i hi
  apply hs i
  exact fun _ hj => reverse_cols ok (singleton_subset_iff.mpr hi) (h hj)

lemma components {s t : Finset I} (hne : (kept ok p s).Nonempty)
    (h : kept ok p s ⊆ kept ok p t) :
    s.erase p ⊆ t.erase p ∧ cols ok s ⊆ cols ok t := by
  obtain ⟨⟨a,b⟩,hab⟩ := hne
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact ⟨fun i hi => (mem_product.mp (h (mem_product.mpr ⟨hi,hb⟩ : (i,b) ∈ kept ok p s))).1,
         fun j hj => (mem_product.mp (h (mem_product.mpr ⟨ha,hj⟩ : (a,j) ∈ kept ok p s))).2⟩

/-- A new column certifies closure of the surviving rows on the original board. -/
theorem closed_of_gain {s : Finset I} (hs : Closed ok s)
    (gain : cols ok s ≠ cols ok (s.erase p)) : Closed ok (s.erase p) := by
  intro i hi
  have hold := reverse_cols ok (erase_subset p s)
  have his : i ∈ s := hs i (fun _ hj => hi (hold hj))
  refine mem_erase.mpr ⟨?_, his⟩
  intro heq
  subst i
  apply gain
  refine Subset.antisymm hold ?_
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro k hk
  by_cases h : k = p
  · subst k
    exact (mem_filter.mp (hi hj)).2 p (mem_singleton_self _)
  · exact (mem_filter.mp hj).2 k (mem_erase.mpr ⟨h, hk⟩)

/-- Nonempty surviving cells have at most one strict container among the
    original closed rectangles. The candidate must gain a column. -/
theorem strict_iff {s t : Finset I} (hs : Closed ok s)
    (hne : (kept ok p s).Nonempty) :
    kept ok p s ⊂ kept ok p t ↔ t = s.erase p ∧ cols ok s ≠ cols ok t := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨hr, hc⟩ := components ok p hne h
    have hts := reverse_closed ok hs hc
    have gain : cols ok s ≠ cols ok t := by
      intro heq
      apply hn
      intro x hx
      obtain ⟨hi,hj⟩ := mem_product.mp hx
      exact mem_product.mpr ⟨erase_subset_erase p hts hi, heq.symm ▸ hj⟩
    have hpt : p ∉ t := by
      intro hpt
      apply gain
      refine Subset.antisymm hc (reverse_cols ok ?_)
      intro i hi
      by_cases h : i = p
      · exact h.symm ▸ hpt
      · exact (mem_erase.mp (hr (mem_erase.mpr ⟨h,hi⟩))).2
    exact ⟨Subset.antisymm
      (fun i hi => mem_erase.mpr ⟨fun e => hpt (e ▸ hi), hts hi⟩)
      (fun _ hi => (mem_erase.mp (hr hi)).2), gain⟩
  · rintro ⟨rfl, gain⟩
    have hc := reverse_cols ok (erase_subset p s)
    have h : kept ok p s ⊆ kept ok p (s.erase p) := by
      intro x hx
      obtain ⟨hi,hj⟩ := mem_product.mp hx
      exact mem_product.mpr ⟨by simpa using hi, hc hj⟩
    exact ⟨h, fun hr => gain (Subset.antisymm hc
      (components ok p (hne.mono h) hr).2)⟩

/-- If the candidate exists, every nonnegative integral price test on
    it implies the original test, without changing the price vector. -/
theorem prune {s : Finset I} (hs : Closed ok s)
    (hne : (kept ok p s).Nonempty) (gain : cols ok s ≠ cols ok (s.erase p))
    (w : I × J → Nat) (d : Nat) (h : (∑ e ∈ kept ok p (s.erase p), w e) ≤ d) :
    (∑ e ∈ kept ok p s, w e) ≤ d := by
  have hsub := ((strict_iff ok p hs hne).2 ⟨rfl, gain⟩).1
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans h

end Rectangle

section Price

variable {α : Type} [DecidableEq α]

/-- Separate one test from all tests that do not contain it.
    No unproved assumption on distinct tests is implicit in this statement. -/
theorem necessary (u : Finset α) (r b d : Nat) (hr : r ≤ b)
    (lo : (u.card - 1) * r ≤ d) (hi : d < u.card * r) :
    ∃ w : α → Nat, (∀ x, w x ≤ b) ∧ d < ∑ x ∈ u, w x ∧
        ∀ v : Finset α, ¬ u ⊆ v → (∑ x ∈ v, w x) ≤ d := by
  let w := fun x => if x ∈ u then r else 0
  have load (v : Finset α) : (∑ x ∈ v, w x) = (v ∩ u).card * r := by
    change (∑ x ∈ v, if x ∈ u then r else 0) = _
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    have h : v.filter (fun x => x ∈ u) = v ∩ u := by ext; simp
    rw [h]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x
    unfold w
    split
    · exact hr
    · exact Nat.zero_le _
  · rw [load, inter_self]
    exact hi
  · intro v hn
    have hlt : (v ∩ u).card < u.card :=
      card_lt_card ⟨inter_subset_right, fun h => hn (fun _ hx => (mem_inter.mp (h hx)).1)⟩
    rw [load]
    exact (Nat.mul_le_mul_right r (show (v ∩ u).card ≤ u.card - 1 by omega)).trans lo

theorem cap3000 (u : Finset α)
    (h : u.card = 45 ∨ u.card = 48 ∨ u.card = 49 ∨ u.card = 50 ∨ u.card = 54) :
    ∃ w : α → Nat, (∀ x, w x ≤ 68) ∧ 3000 < ∑ x ∈ u, w x ∧
        ∀ v : Finset α, ¬ u ⊆ v → (∑ x ∈ v, w x) ≤ 3000 := by
  rcases h with h | h | h | h | h
  · apply necessary u 67 <;> omega
  · apply necessary u 63 <;> omega
  · apply necessary u 62 <;> omega
  · apply necessary u 61 <;> omega
  · apply necessary u 56 <;> omega

end Price
end
end FreeRow
