import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem OG.S196e1ee2e6a5f61e85245c903f60a50a : ∀ (n e : ℕ), let F := ZMod 2; let X := (Fin n × Fin 3) → F; ∀ A B C : Submodule F X, Module.finrank F ↥(A) = n → Module.finrank F ↥(B) = n → Module.finrank F ↥(C) = n → Disjoint A B → Disjoint A C → Disjoint B C → Module.finrank F ↥(A ⊔ B ⊔ C) + e = 3*n → ∀ H : Submodule F X, H ≤ ((A ⊔ B) ⊓ (A ⊔ C) ⊓ (B ⊔ C)) → ∀ d : ℕ, e ≤ d → Module.finrank F ↥(H) ≤ 2*d := by
  intro n e F X A B C hA hB hC _hAB _hAC _hBC hdef H hH d hed
  -- Subadditivity suffices even without the disjointness assumptions.
  have pair (U V : Submodule F X) :
      Module.finrank F ↥(U ⊔ V) ≤ Module.finrank F U + Module.finrank F V := by
    exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V)
  have ab := pair A B
  have ac := pair A C
  have bc := pair B C
  -- H meets C in at most e dimensions, since H lies in A + B.
  have cap : H ⊓ C ≤ (A ⊔ B) ⊓ C :=
    inf_le_inf (hH.trans (inf_le_left.trans inf_le_left)) le_rfl
  have hcap : Module.finrank F ↥(H ⊓ C) ≤ e := by
    have := Submodule.finrank_mono cap
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
    omega
  -- Adjoining C to H stays inside the intersection of A + C and B + C.
  have join : H ⊔ C ≤ (A ⊔ C) ⊓ (B ⊔ C) :=
    sup_le (le_inf (hH.trans (inf_le_left.trans inf_le_right)) (hH.trans inf_le_right))
      (le_inf le_sup_right le_sup_right)
  have hjoin : Module.finrank F ↥(H ⊔ C) ≤ n + e := by
    have := Submodule.finrank_mono join
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ C) (B ⊔ C)
    rw [sup_sup_sup_comm A C B C, sup_idem] at dim
    omega
  have dim := Submodule.finrank_sup_add_finrank_inf_eq H C
  omega
