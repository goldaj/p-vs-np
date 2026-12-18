import CubicScoreTerms
import CubicFlagGeometry

namespace CubicScoreGlue
open CubicBlocks CubicScoreTerms
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]

abbrev img (q : V →ₗ[K] W) (I : Finset (Fin 3)) := (zeroSpace I).map q

theorem img_inter (q : V →ₗ[K] W) (I J : Finset (Fin 3)) :
    img q (I ∩ J) = img q I ⊔ img q J := by
  change (zeroSpace (I ∩ J)).map q = _
  rw [zeroSpace_sup, Submodule.map_sup]

theorem zero_empty : zeroSpace (∅ : Finset (Fin 3)) = ⊤ := by
  ext x
  simp [mem_zeroSpace]

theorem zero_full : zeroSpace (Finset.univ : Finset (Fin 3)) = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [Submodule.mem_bot]
    funext i
    exact (mem_zeroSpace _ x).1 hx i (Finset.mem_univ _)
  · intro hx
    rw [Submodule.mem_bot] at hx
    subst x
    exact Submodule.zero_mem _

theorem price (q : V →ₗ[K] W) (z : W) (I : Finset (Fin 3)) (n : Nat)
    (h : Module.finrank K (zeroSpace I) = n) :
    CubicXorCount.countI (points q z) (inZero I) =
      CubicAbstract.term (2^n) (Module.finrank K (img q I)) (CubicFlagGeometry.mb z (img q I)) := by
  classical
  rw [term_card_by_rank]
  simp only [CubicAbstract.term, CubicFlagGeometry.mb, h, img]
  split <;> simp_all

theorem all_blocks (q : V →ₗ[K] W) (hq : Function.Surjective q) :
    img q ({1,2} : Finset (Fin 3)) ⊔ img q {0,2} ⊔ img q {0,1} = ⊤ := by
  rw [← img_inter, ← img_inter]
  have h : (({1,2} : Finset (Fin 3)) ∩ {0,2}) ∩ {0,1} = ∅ := by decide
  rw [h, img, zero_empty, Submodule.map_top, LinearMap.range_eq_top.2 hq]

theorem weight_full (q : V →ₗ[K] W) (z : W) :
    CubicXorCount.countI (points q z) (inZero (Finset.univ : Finset (Fin 3))) =
    if CubicFlagGeometry.zb z then 1 else 0 := by
  classical
  rw [price q z _ 0 rank_triple]
  have h : img q Finset.univ = ⊥ := by rw [img, zero_full, Submodule.map_bot]
  rw [h]
  simp [CubicAbstract.term, CubicFlagGeometry.mb, CubicFlagGeometry.zb]

#print axioms all_blocks
#print axioms weight_full
end CubicScoreGlue
