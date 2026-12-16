import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/- Each right-hand side is a standalone proposition.
   The companion file proves both without using these definitions. -/

def ProposedLower : Prop :=
  ∀ n r : ℤ, 2*r ≤ n → 3 ≤ r →
  let J := Finset.range n.toNat
  let V := (((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))).toList
  let R := V.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
  let C := (V.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).reverse
  let cost := fun (S T : List (ℤ × ℤ)) =>
    ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum
  let cut := fun (s : List (ℤ × ℤ)) (k : ℕ) => cost (s.take k) R + cost (s.take k) C
  ∀ s : List (ℤ × ℤ), s.Perm R → ∃ k ≤ s.length, 4*r-6 ≤ cut s k

def ProposedUpper : Prop :=
  ∀ n r : ℤ, 2*r ≤ n → 4 ≤ r →
  let J := Finset.range n.toNat
  let V := (((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))).toList
  let R := V.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
  let C := (V.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).reverse
  let cost := fun (S T : List (ℤ × ℤ)) =>
    ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum
  let cut := fun (s : List (ℤ × ℤ)) (k : ℕ) => cost (s.take k) R + cost (s.take k) C
  ∃ s : List (ℤ × ℤ), s.Perm R ∧ ∀ k : ℕ, cut s k ≤ 4*r-6
