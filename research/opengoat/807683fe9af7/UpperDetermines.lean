import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Ring.Defs
import Lean.Elab.Tactic.Omega
open scoped BigOperators
namespace DotPencil
set_option maxHeartbeats 500000

theorem upperDetermines {K : Type*} [Ring K] {n s : Nat}
    (D C : Fin s → Fin n → Fin n → K)
    (X : Fin n → Fin n → K)
    (htri : ∀ a i u, u < i → D a i u = 0)
    (hfix : ∀ i j, X i j =
      ∑ a, ∑ u, ∑ v, D a i u * X v u * C a j v)
    (hupper : ∀ i j, i ≤ j → X i j = 0) :
    ∀ i j, X i j = 0 := by
  have work (b : Nat) : ∀ i j : Fin n, n - i.val = b → X i j = 0 := by
    induction b using Nat.strong_induction_on with
    | ind b ind =>
      intro i j hb
      rw [hfix]
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun u _ => ?_))
      refine Finset.sum_eq_zero (fun v _ => ?_)
      by_cases hui : u < i
      · simp [htri a i u hui]
      · by_cases hvu : v ≤ u
        · simp [hupper v u hvu]
        · have hv : i.val < v.val := by
            change ¬ u.val < i.val at hui
            change ¬ v.val ≤ u.val at hvu
            omega
          have hd : n - v.val < b := by
            have hi := i.isLt
            have hv' := v.isLt
            omega
          simp [ind (n - v.val) hd v u rfl]
  exact fun i j => work (n - i.val) i j rfl

#print axioms DotPencil.upperDetermines
theorem upperInjective {K : Type*} [Ring K] {n s : Nat}
    (D C : Fin s → Fin n → Fin n → K)
    (X Y : Fin n → Fin n → K)
    (htri : ∀ a i u, u < i → D a i u = 0)
    (hX : ∀ i j, X i j =
      ∑ a, ∑ u, ∑ v, D a i u * X v u * C a j v)
    (hY : ∀ i j, Y i j =
      ∑ a, ∑ u, ∑ v, D a i u * Y v u * C a j v)
    (hupper : ∀ i j, i ≤ j → X i j = Y i j) :
    X = Y := by
  have hd := upperDetermines D C (fun i j => X i j - Y i j) htri
    (by intro i j
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
        rw [← hX i j, ← hY i j])
    (by intro i j h; simp [hupper i j h])
  funext i j
  exact sub_eq_zero.mp (hd i j)

#print axioms DotPencil.upperInjective
end DotPencil
