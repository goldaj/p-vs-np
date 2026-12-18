import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace CubicRankGeometry
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Module.Finite (ZMod 2) X]
noncomputable abbrev rk (A : Submodule (ZMod 2) X) := Module.finrank (ZMod 2) A

theorem upper (A B : Submodule (ZMod 2) X) : rk (A ⊔ B) ≤ rk A + rk B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  change rk (A ⊔ B) + rk (A ⊓ B) = rk A + rk B at h
  omega

theorem pair_zero (A B : Submodule (ZMod 2) X)
    (h : rk (A ⊔ B) = rk A + rk B)
    {z : X} (ha : z ∈ A) (hb : z ∈ B) : z = 0 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A B
  change rk (A ⊔ B) + rk (A ⊓ B) = rk A + rk B at hh
  have hi : rk (A ⊓ B) = 0 := by omega
  have he : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hi
  have hm : z ∈ A ⊓ B := ⟨ha,hb⟩
  rw [he] at hm
  simpa using hm

theorem shared_inf (A B C : Submodule (ZMod 2) X)
    (hS : A ⊔ B ⊔ C = ⊤)
    (hfull : rk A + rk B + rk C = rk (⊤ : Submodule (ZMod 2) X)) :
    (A ⊔ B) ⊓ (A ⊔ C) = A := by
  have hu : (A ⊔ B) ⊔ (A ⊔ C) = (⊤ : Submodule (ZMod 2) X) := by
    calc
      (A ⊔ B) ⊔ (A ⊔ C) = (A ⊔ B) ⊔ C := by ac_rfl
      _ = ⊤ := hS
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) (A ⊔ C)
  change rk ((A ⊔ B) ⊔ (A ⊔ C)) + rk ((A ⊔ B) ⊓ (A ⊔ C)) =
    rk (A ⊔ B) + rk (A ⊔ C) at hdim
  rw [hu] at hdim
  have hab := upper A B
  have hac := upper A C
  have hle : A ≤ (A ⊔ B) ⊓ (A ⊔ C) := le_inf le_sup_left le_sup_left
  exact (Submodule.eq_of_le_of_finrank_le hle (by change rk ((A ⊔ B) ⊓ (A ⊔ C)) ≤ rk A; omega)).symm

theorem triple_zero (A B C : Submodule (ZMod 2) X)
    (hS : A ⊔ B ⊔ C = ⊤)
    (hfull : rk A + rk B + rk C = rk (⊤ : Submodule (ZMod 2) X))
    {z : X} (hab : z ∈ A ⊔ B) (hac : z ∈ A ⊔ C) (hbc : z ∈ B ⊔ C) :
    z = 0 := by
  have hTop : A ⊔ (B ⊔ C) = ⊤ := by simpa [sup_assoc] using hS
  have hz : z ∈ (A ⊔ B) ⊓ (A ⊔ C) := ⟨hab,hac⟩
  rw [shared_inf A B C hS hfull] at hz
  have hb := upper B C
  have hq := upper A (B ⊔ C)
  rw [hTop] at hq
  have hpair : rk (A ⊔ (B ⊔ C)) = rk A + rk (B ⊔ C) := by
    rw [hTop]
    omega
  exact pair_zero A (B ⊔ C) hpair hz hbc

#print axioms pair_zero
#print axioms triple_zero
theorem modular_flag (A B C : Submodule (ZMod 2) X)
    (hab : rk (A ⊔ B) = rk A)
    (hac : rk (A ⊔ C) = rk A + rk C)
    {z : X} (ha : z ∈ A) (hbc : z ∈ B ⊔ C) : z ∈ B := by
  have he : A = A ⊔ B := Submodule.eq_of_le_of_finrank_le le_sup_left (by
    change rk (A ⊔ B) ≤ rk A
    omega)
  have hBA : B ≤ A := by
    rw [he]
    exact le_sup_right
  obtain ⟨b,hb,c,hc,h⟩ := Submodule.mem_sup.mp hbc
  have hz : z - b = c := by rw [← h]; abel
  have hCA : c ∈ A := hz ▸ A.sub_mem ha (hBA hb)
  have hc0 : c = 0 := pair_zero A C hac hCA hc
  rw [hc0, add_zero] at h
  exact h ▸ hb

#print axioms modular_flag
end CubicRankGeometry

