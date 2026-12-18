import CubicScoreGlue

namespace CubicScoreGlue
open CubicBlocks CubicScoreTerms CubicAbstract CubicFlagGeometry CubicRankGeometry
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
noncomputable def centeredSupport (x : V) : Bool :=
  Bool.xor (Bool.xor (inZero {0} x) (inZero {1} x)) (inZero {2} x)

noncomputable def geometricScore (z : W) (A B C : Submodule K W) : Int :=
  score (rk A) (rk B) (rk C) (rk (A ⊔ B)) (rk (A ⊔ C)) (rk (B ⊔ C))
    (mask z A B C) (zb z)

theorem score_eq (q : V →ₗ[K] W) (z : W) :
    CubicXorCount.countI (points q z) centeredSupport =
      geometricScore z (img q {1,2}) (img q {0,2}) (img q {0,1}) := by
  classical
  have H := xor_terms q z ({0} : Finset (Fin 3)) {1} {2}
  have u01 : ({0} : Finset (Fin 3)) ∪ {1} = {0,1} := by decide
  have u02 : ({0} : Finset (Fin 3)) ∪ {2} = {0,2} := by decide
  have u12 : ({1} : Finset (Fin 3)) ∪ {2} = {1,2} := by decide
  have ut : ({0,1} : Finset (Fin 3)) ∪ {2} = Finset.univ := by decide
  rw [u01,u02,u12,ut] at H
  rw [price q z {0} 6 (rank_single 0),price q z {1} 6 (rank_single 1),
    price q z {2} 6 (rank_single 2), price q z {0,1} 3 (rank_double 0 1 (by decide)),
    price q z {0,2} 3 (rank_double 0 2 (by decide)),
    price q z {1,2} 3 (rank_double 1 2 (by decide)), weight_full] at H
  have h0 := img_inter q ({0,2} : Finset (Fin 3)) {0,1}
  have h1 := img_inter q ({1,2} : Finset (Fin 3)) {0,1}
  have h2 := img_inter q ({1,2} : Finset (Fin 3)) {0,2}
  have i0 : ({0,2} : Finset (Fin 3)) ∩ {0,1} = {0} := by decide
  have i1 : ({1,2} : Finset (Fin 3)) ∩ {0,1} = {1} := by decide
  have i2 : ({1,2} : Finset (Fin 3)) ∩ {0,2} = {2} := by decide
  rw [i0] at h0
  rw [i1] at h1
  rw [i2] at h2
  rw [h0,h1,h2] at H
  change CubicXorCount.countI (points q z) centeredSupport = _ at H
  rw [H]
  let A := img q {1,2}
  let B := img q {0,2}
  let C := img q {0,1}
  change _ = geometricScore z A B C
  have hp := packing (mb z A) (mb z B) (mb z C) (mb z (A ⊔ B)) (mb z (A ⊔ C)) (mb z (B ⊔ C))
  dsimp only at hp
  rcases hp with ⟨hA,hB,hC,hAB,hAC,hBC,_⟩
  simp only [geometricScore, score, mask,hA,hB,hC,hAB,hAC,hBC]
  change term 64 (rk (B ⊔ C)) (mb z (B ⊔ C)) +
    term 64 (rk (A ⊔ C)) (mb z (A ⊔ C)) + term 64 (rk (A ⊔ B)) (mb z (A ⊔ B)) -
    2 * (term 8 (rk C) (mb z C) + term 8 (rk B) (mb z B) + term 8 (rk A) (mb z A)) +
    4 * (if zb z then 1 else 0) = _
  have small (U : Submodule K W) (p : Bool) (h : rk U ≤ 3) : 2 * term 8 (rk U) p = term 16 (rk U) p := by
    rcases (show rk U = 0 ∨ rk U = 1 ∨ rk U = 2 ∨ rk U = 3 by omega) with h'|h'|h'|h' <;>
      rw [h'] <;> cases p <;> decide
  have rankA : rk A ≤ 3 := (Submodule.finrank_map_le q (zeroSpace {1,2})).trans (le_of_eq (rank_double 1 2 (by decide)))
  have rankB : rk B ≤ 3 := (Submodule.finrank_map_le q (zeroSpace {0,2})).trans (le_of_eq (rank_double 0 2 (by decide)))
  have rankC : rk C ≤ 3 := (Submodule.finrank_map_le q (zeroSpace {0,1})).trans (le_of_eq (rank_double 0 1 (by decide)))
  have sa := small A (mb z A) rankA
  have sb := small B (mb z B) rankB
  have sc := small C (mb z C) rankC
  cases hZ : zb z <;> simp only [hZ, Bool.false_eq_true, if_false, if_true] <;> omega
#print axioms score_eq
end CubicScoreGlue
