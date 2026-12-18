import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Basic

namespace CubicQuotientCard

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev V (n : Nat) := Fin n → ZMod 2

theorem finite_binary_card (W : Type*) [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem quotient_card (n : Nat) (L : Submodule (ZMod 2) (V n)) :
    Nat.card ((V n) ⧸ L) = 2 ^ (n - Module.finrank (ZMod 2) L) := by
  have h := L.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at h
  rw [finite_binary_card]
  congr 1
  omega

theorem direction_rank_from_card (n d : Nat) (L : Submodule (ZMod 2) (V n))
    (h : Nat.card L = 2 ^ d) : Module.finrank (ZMod 2) L = d := by
  rw [finite_binary_card] at h
  have hf : Function.Injective (fun k : Nat => (2 : Nat)^k) :=
    Nat.pow_right_injective (show (2 : Nat) ≤ 2 by decide)
  exact hf h

theorem quotient_card_from_direction_card (n d : Nat) (L : Submodule (ZMod 2) (V n))
    (h : Nat.card L = 2 ^ d) : Nat.card ((V n) ⧸ L) = 2 ^ (n - d) := by
  rw [quotient_card, direction_rank_from_card n d L h]

#print axioms finite_binary_card
#print axioms quotient_card_from_direction_card
noncomputable def fiberKer
    {X W : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W] (f : X →ₗ[ZMod 2] W) (x : X) :
    {z : X // f z = f x} ≃ f.ker where
  toFun z := ⟨z.val - x, by simp [LinearMap.mem_ker, map_sub, z.property]⟩
  invFun z := ⟨z.val + x, by
    have h : f z.val = 0 := LinearMap.mem_ker.mp z.property
    simp [map_add, h]⟩
  left_inv z := Subtype.ext (sub_add_cancel z.val x)
  right_inv z := Subtype.ext (add_sub_cancel_right z.val x)

theorem nonempty_fiber_card {X W : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [Module.Finite (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W] (f : X →ₗ[ZMod 2] W) (x : X) :
    Nat.card {z : X // f z = f x} = 2 ^ (Module.finrank (ZMod 2) X - Module.finrank (ZMod 2) f.range) := by
  have h := f.finrank_range_add_finrank_ker
  have hk : Module.finrank (ZMod 2) f.ker = Module.finrank (ZMod 2) X - Module.finrank (ZMod 2) f.range := by omega
  rw [Nat.card_congr (fiberKer f x), finite_binary_card, hk]

theorem fiber_card_if {X W : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [Module.Finite (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W] (f : X →ₗ[ZMod 2] W) (y : W) :
    Nat.card {z : X // f z = y} =
      (by classical exact if y ∈ f.range then 2 ^ (Module.finrank (ZMod 2) X - Module.finrank (ZMod 2) f.range) else 0) := by
  classical
  split_ifs with h
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.mp h
    subst y
    exact nonempty_fiber_card f x
  · let _ : IsEmpty {z : X // f z = y} :=
      ⟨fun z => h (LinearMap.mem_range.mpr ⟨z.1, z.2⟩)⟩
    exact Nat.card_of_isEmpty

noncomputable def fiberRestrictEquiv
    {X W : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W]
    (f : X →ₗ[ZMod 2] W) (L : Submodule (ZMod 2) X) (y : W) :
    {z : X // z ∈ L ∧ f z = y} ≃ {z : L // (f.comp L.subtype) z = y} where
  toFun z := ⟨⟨z.val,z.property.1⟩,z.property.2⟩
  invFun z := ⟨z.val.val,⟨z.val.property,z.property⟩⟩
  left_inv z := Subtype.ext rfl
  right_inv z := Subtype.ext rfl

theorem restricted_fiber_card
    {X W : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Module.Finite (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W]
    (f : X →ₗ[ZMod 2] W) (L : Submodule (ZMod 2) X) (y : W) :
    Nat.card {z : X // z ∈ L ∧ f z = y} =
      (by classical exact if y ∈ (f.comp L.subtype).range then
        2 ^ (Module.finrank (ZMod 2) L - Module.finrank (ZMod 2) (f.comp L.subtype).range)
        else 0) := by
  rw [Nat.card_congr (fiberRestrictEquiv f L y)]
  exact fiber_card_if (f.comp L.subtype) y

#print axioms restricted_fiber_card
#print axioms fiber_card_if
end CubicQuotientCard

