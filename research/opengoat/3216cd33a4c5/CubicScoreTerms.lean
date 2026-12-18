import CubicBlocks
import CubicQuotientCard
import CubicXorCount

namespace CubicScoreTerms
open CubicBlocks
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {W : Type*} [AddCommGroup W] [Module K W]

noncomputable def points (q : V →ₗ[K] W) (z : W) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => q x = z)

noncomputable def inZero (I : Finset (Fin 3)) (x : V) : Bool :=
  @decide (x ∈ zeroSpace I) (Classical.propDecidable _)

theorem mem_points (q : V →ₗ[K] W) (z : W) (x : V) :
    x ∈ points q z ↔ q x = z := by
  classical
  simp [points]

theorem term_card (q : V →ₗ[K] W) (z : W) (I : Finset (Fin 3)) :
    CubicXorCount.countI (points q z) (inZero I) =
    (Nat.card {x : V // x ∈ zeroSpace I ∧ q x=z} : Int) := by
  classical
  rw [CubicXorCount.countI_card]
  have h : Nat.card {x : V // x ∈ zeroSpace I ∧ q x=z} =
      ((points q z).filter (fun x => inZero I x)).card := by
    refine Nat.subtype_card _ ?_
    intro x
    simp [inZero,mem_points,and_comm]
  rw [h]

theorem power_ratio (m n : Nat) (h : n ≤ m) :
    (2 : Nat)^m / 2^n = 2^(m-n) := by
  exact Nat.pow_div h (by decide)

theorem term_card_by_rank (q : V →ₗ[K] W) (z : W) (I : Finset (Fin 3)) :
    CubicXorCount.countI (points q z) (inZero I) =
      (by classical exact if z ∈ (zeroSpace I).map q then
        (2 ^ Module.finrank K (zeroSpace I) / 2 ^ Module.finrank K ((zeroSpace I).map q) : Nat) else 0) := by
  classical
  rw [term_card, CubicQuotientCard.restricted_fiber_card]
  rw [range_restrict]
  have h : Module.finrank K ((zeroSpace I).map q) ≤ Module.finrank K (zeroSpace I) :=
    Submodule.finrank_map_le q (zeroSpace I)
  rw [power_ratio _ _ h]
  split_ifs <;> rfl

theorem and_inZero (I J : Finset (Fin 3)) (x : V) :
    (inZero I x && inZero J x) = inZero (I ∪ J) x := by
  classical
  simp [inZero, zeroSpace_inter, Submodule.mem_inf]

#print axioms term_card_by_rank
#print axioms and_inZero
theorem xor_terms (q : V →ₗ[K] W) (z : W) (I J L : Finset (Fin 3)) :
    CubicXorCount.countI (points q z)
      (fun x => Bool.xor (Bool.xor (inZero I x) (inZero J x)) (inZero L x)) =
      CubicXorCount.countI (points q z) (inZero I) +
      CubicXorCount.countI (points q z) (inZero J) +
      CubicXorCount.countI (points q z) (inZero L) -
      2 * (CubicXorCount.countI (points q z) (inZero (I ∪ J)) +
        CubicXorCount.countI (points q z) (inZero (I ∪ L)) +
        CubicXorCount.countI (points q z) (inZero (J ∪ L))) +
      4 * CubicXorCount.countI (points q z) (inZero ((I ∪ J) ∪ L)) := by
  simpa only [and_inZero, Bool.and_assoc] using
    CubicXorCount.exact_count (points q z) (inZero I) (inZero J) (inZero L)

#print axioms xor_terms
end CubicScoreTerms
