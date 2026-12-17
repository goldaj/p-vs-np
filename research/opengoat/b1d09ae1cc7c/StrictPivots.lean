import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

theorem strictPivotMarksIndependent
    {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {m : Nat} (S : Nat → Submodule K W) (hS : Antitone S)
    (p : Fin m → Nat) (hp : StrictMono p)
    (v : Fin m → W)
    (h_in : ∀ i, v i ∈ S (p i))
    (h_out : ∀ i, v i ∉ S (p i + 1)) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff]
  intro l heq
  by_contra hn
  have hne : l.support.Nonempty := by
    by_contra hnil
    exact hn (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hnil))
  let i := l.support.min' hne
  have hi : i ∈ l.support := Finset.min'_mem _ _
  have hnz : l i ≠ 0 := Finsupp.mem_support_iff.mp hi
  change (∑ j ∈ l.support, l j • v j) = 0 at heq
  rw [← Finset.sum_erase_add _ _ hi] at heq
  have hrest : (∑ j ∈ l.support.erase i, l j • v j) ∈ S (p i + 1) := by
    apply Submodule.sum_mem
    intro j hj
    have hij : i < j := lt_of_le_of_ne
      (Finset.min'_le _ _ (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
    exact (S (p i + 1)).smul_mem _ (hS (Nat.succ_le_of_lt (hp hij)) (h_in j))
  have hlead : l i • v i = -(∑ j ∈ l.support.erase i, l j • v j) :=
    eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using heq)
  have hh : l i • v i ∈ S (p i + 1) := by
    rw [hlead]
    exact (S (p i + 1)).neg_mem hrest
  have hv := (S (p i + 1)).smul_mem (l i)⁻¹ hh
  rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hv
  exact h_out i hv

#print axioms strictPivotMarksIndependent
