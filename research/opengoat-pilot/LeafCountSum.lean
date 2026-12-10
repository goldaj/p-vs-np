import PEqualNP.Defs.DeMorganFormula
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open PEqualNP.MetaComplexity

theorem OG.Sd220902e6eee48f8dd521b8f50514a38 :
    ∀ (n : ℕ) (cnt : DMFormula n → Fin n → ℕ),
      (∀ j b i, cnt (DMFormula.lit j b) i = if j = i then 1 else 0) →
      (∀ φ ψ i, cnt (DMFormula.and φ ψ) i = cnt φ i + cnt ψ i) →
      (∀ φ ψ i, cnt (DMFormula.or φ ψ) i = cnt φ i + cnt ψ i) →
      ∀ φ : DMFormula n, ∑ i, cnt φ i = φ.leaves := by
  intro n cnt hLit hAnd hOr f
  induction f with
  | lit j b =>
    simp [hLit, DMFormula.leaves]
  | and l r hl hr =>
    simp only [hAnd, Finset.sum_add_distrib, hl, hr, DMFormula.leaves]
  | or l r hl hr =>
    simp only [hOr, Finset.sum_add_distrib, hl, hr, DMFormula.leaves]

#print axioms OG.Sd220902e6eee48f8dd521b8f50514a38
