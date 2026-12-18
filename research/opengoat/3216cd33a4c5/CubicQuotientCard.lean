import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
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
end CubicQuotientCard

