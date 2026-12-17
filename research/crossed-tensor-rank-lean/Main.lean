/-
Rank factorization adapted from CslibFrontier Matrix/Rank.lean, commit
7c25159ebb6c524deab1ccb0128ec99b9b4c1baf.
Copyright (c) 2026 Samuel Schlesinger. Authors: Samuel Schlesinger, Karn Seth.
Licensed under Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing

open scoped Kronecker
open Matrix

namespace DotCrossRank

-- The column-space basis is the standard rank factorization.
private theorem factor {K : Type*} [Field K] {m n : Type*} [Fintype n]
    (M : Matrix m n K) :
    ∃ B : Matrix m (Fin M.rank) K, ∃ C : Matrix (Fin M.rank) n K,
      M = B * C := by
  classical
  let V := Submodule.span K (Set.range M.col)
  have : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range M.col)
  let e := (Module.finBasis K V).reindex (finCongr (Matrix.rank_eq_finrank_span_cols M).symm)
  let v (i : n) : V := ⟨M.col i, Submodule.subset_span ⟨i,rfl⟩⟩
  refine ⟨Matrix.of (fun i j => ((e j : V) : m → K) i),
    Matrix.of (fun j i => e.repr (v i) j), ?_⟩
  ext i j
  have hh := congrArg (fun w : V => (w : m → K) i) (e.sum_repr (v j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hh
  simpa [Matrix.mul_apply, v, mul_comm] using hh.symm

private theorem compression {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n K) :
    ∃ L : Matrix (Fin M.rank) m K, ∃ R : Matrix n (Fin M.rank) K,
      L * M * R = 1 := by
  classical
  obtain ⟨B,C,h⟩ := factor M
  generalize he : M.rank = r at B C h ⊢
  have hB : Bᵀ.rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_transpose, Fintype.card_fin]
    refine le_antisymm (by simpa using Matrix.rank_le_card_width B) ?_
    have hb := Matrix.rank_mul_le_left B C
    rw [← h, he] at hb
    exact hb
  have hC : C.rank = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    refine le_antisymm (by simpa using Matrix.rank_le_card_height C) ?_
    have hc := Matrix.rank_mul_le_right B C
    rw [← h, he] at hc
    exact hc
  obtain ⟨L,hL⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hB)
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hC)
  have hLt : Lᵀ * B = 1 := by
    rw [← transpose_transpose B, ← transpose_mul, hL, transpose_one]
  refine ⟨Lᵀ,R,?_⟩
  rw [h, ← Matrix.mul_assoc Lᵀ B C, hLt, Matrix.one_mul, hR]

private theorem rankProduct {K : Type*} [Field K] {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix m n K) (N : Matrix p q K) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨A,B,hM⟩ := factor M
    obtain ⟨C,D,hN⟩ := factor N
    calc
      (M ⊗ₖ N).rank = ((A ⊗ₖ C) * (B ⊗ₖ D)).rank := by
        have hprod : M ⊗ₖ N = (A ⊗ₖ C) * (B ⊗ₖ D) := by
          calc
            M ⊗ₖ N = (A * B) ⊗ₖ (C * D) := congrArg₂ Matrix.kronecker hM hN
            _ = _ := Matrix.mul_kronecker_mul A B C D
        rw [hprod]
      _ ≤ (A ⊗ₖ C).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank * N.rank := by
        simpa using Matrix.rank_le_card_width (A ⊗ₖ C)
  · obtain ⟨L,R,hM⟩ := compression M
    obtain ⟨P,Q,hN⟩ := compression N
    let T := ((L ⊗ₖ P) * (M ⊗ₖ N)) * (R ⊗ₖ Q)
    have hT : T = 1 := by
      dsimp [T]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hM, hN]
      exact Matrix.one_kronecker_one
    calc
      M.rank * N.rank = T.rank := by rw [hT, Matrix.rank_one, Fintype.card_prod]; simp
      _ ≤ ((L ⊗ₖ P) * (M ⊗ₖ N)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (M ⊗ₖ N).rank := Matrix.rank_mul_le_right _ _

theorem crossing {K : Type*} [Field K] {a b c d : Nat}
    (F : Matrix (Fin a) (Fin d) K) (G : Matrix (Fin b) (Fin c) K) :
    (Matrix.of (fun (p : Fin a × Fin b) (r : Fin c × Fin d) =>
      F p.1 r.2 * G p.2 r.1)).rank = F.rank * G.rank := by
  have hs : Matrix.of (fun (p : Fin a × Fin b) (r : Fin c × Fin d) =>
      F p.1 r.2 * G p.2 r.1) =
      (F ⊗ₖ G).submatrix (Equiv.refl _) (Equiv.prodComm _ _) := rfl
  rw [hs, Matrix.rank_submatrix]
  exact rankProduct F G

end DotCrossRank

namespace OG
theorem Sd7274d948046bfa2f404111150c165c0 :
    ∀ {K : Type*} [Field K] {a b c d : ℕ}
      (F : Matrix (Fin a) (Fin d) K) (G : Matrix (Fin b) (Fin c) K),
    (Matrix.of (fun (p : Fin a × Fin b) (r : Fin c × Fin d) =>
      F p.1 r.2 * G p.2 r.1)).rank = F.rank * G.rank := by
  intro K _ a b c d F G
  exact DotCrossRank.crossing F G
end OG
