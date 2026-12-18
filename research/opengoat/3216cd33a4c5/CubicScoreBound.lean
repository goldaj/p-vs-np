import CubicScoreEq

namespace CubicScoreGlue
open CubicBlocks CubicAbstract CubicFlagGeometry CubicRankGeometry
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
theorem unpackScore (z : W) (A B C : Submodule K W) :
    geometricScore z A B C =
      (if zb z then 4 else 0) - term 16 (rk A) (mb z A) - term 16 (rk B) (mb z B) -
      term 16 (rk C) (mb z C) + term 64 (rk (A ⊔ B)) (mb z (A ⊔ B)) +
      term 64 (rk (A ⊔ C)) (mb z (A ⊔ C)) + term 64 (rk (B ⊔ C)) (mb z (B ⊔ C)) := by
  have H := packing (mb z A) (mb z B) (mb z C) (mb z (A ⊔ B)) (mb z (A ⊔ C)) (mb z (B ⊔ C))
  dsimp only at H
  rcases H with ⟨h0,h1,h2,h3,h4,h5,_⟩
  simp only [geometricScore,score,mask,h0,h1,h2,h3,h4,h5]

theorem score_swap12 (z : W) (A B C : Submodule K W) :
    geometricScore z A B C = geometricScore z B A C := by
  simp only [unpackScore, sup_comm B A]
  omega

theorem score_swap23 (z : W) (A B C : Submodule K W) :
    geometricScore z A B C = geometricScore z A C B := by
  simp only [unpackScore, sup_comm C B]
  omega

#print axioms score_swap12
#print axioms score_swap23
theorem orderedScore (z : W) (A B C : Submodule K W)
    (hs : A ⊔ B ⊔ C = ⊤) (ha : rk A ≤ 3) (hb : rk B ≤ 3) (hc : rk C ≤ 3) :
    ∃ U V' W' : Submodule K W, U ⊔ V' ⊔ W' = ⊤ ∧ rk U ≤ 3 ∧ rk V' ≤ rk U ∧ rk W' ≤ rk V' ∧
      geometricScore z A B C = geometricScore z U V' W' := by
  by_cases hab : rk B ≤ rk A <;> by_cases hac : rk C ≤ rk A <;>
    by_cases hbc : rk C ≤ rk B
  all_goals first
    | exact ⟨A,B,C,hs,ha,by omega,by omega,rfl⟩
    | refine ⟨A,C,B,?_,ha,by omega,by omega,score_swap23 z A B C⟩
      calc A ⊔ C ⊔ B = A ⊔ B ⊔ C := by ac_rfl
           _ = ⊤ := hs
    | refine ⟨C,A,B,?_,hc,by omega,by omega,(score_swap23 z A B C).trans (score_swap12 z A C B)⟩
      calc C ⊔ A ⊔ B = A ⊔ B ⊔ C := by ac_rfl
           _ = ⊤ := hs
    | refine ⟨B,A,C,?_,hb,by omega,by omega,score_swap12 z A B C⟩
      calc B ⊔ A ⊔ C = A ⊔ B ⊔ C := by ac_rfl
           _ = ⊤ := hs
    | refine ⟨B,C,A,?_,hb,by omega,by omega,(score_swap12 z A B C).trans (score_swap23 z B A C)⟩
      calc B ⊔ C ⊔ A = A ⊔ B ⊔ C := by ac_rfl
           _ = ⊤ := hs
    | refine ⟨C,B,A,?_,hc,by omega,by omega,((score_swap12 z A B C).trans (score_swap23 z B A C)).trans (score_swap12 z B C A)⟩
      calc C ⊔ B ⊔ A = A ⊔ B ⊔ C := by ac_rfl
           _ = ⊤ := hs

theorem dimension_four (q : V →ₗ[K] W) (hq : Function.Surjective q) (z : W)
    (hd : rk (⊤ : Submodule K W) = 4) :
    CubicXorCount.countI (CubicScoreTerms.points q z) centeredSupport ≤ 28 := by
  let A := img q {1,2}
  let B := img q {0,2}
  let C := img q {0,1}
  have rankA : rk A ≤ 3 := (Submodule.finrank_map_le q (zeroSpace {1,2})).trans (le_of_eq (rank_double 1 2 (by decide)))
  have rankB : rk B ≤ 3 := (Submodule.finrank_map_le q (zeroSpace {0,2})).trans (le_of_eq (rank_double 0 2 (by decide)))
  have rankC : rk C ≤ 3 := (Submodule.finrank_map_le q (zeroSpace {0,1})).trans (le_of_eq (rank_double 0 1 (by decide)))
  obtain ⟨U,V',W',hSpan,hU,hV,hW,hScore⟩ := orderedScore z A B C (all_blocks q hq) rankA rankB rankC
  have H := subspace_certificate U V' W' hSpan z (Or.inr hd) hU hV hW
  simp only [hd, ite_true] at H
  rw [score_eq]
  change geometricScore z A B C ≤ 28
  rw [hScore]
  exact H

#print axioms orderedScore
#print axioms dimension_four
end CubicScoreGlue
