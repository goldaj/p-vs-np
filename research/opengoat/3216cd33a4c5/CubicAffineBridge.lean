import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
namespace CubicAffineBridge
abbrev V (n : Nat) := Fin n → ZMod 2
theorem add_self_cube (x : V n) : x + x = 0 := by
  funext i
  have t : ∀ b : ZMod 2, b + b = 0 := by decide
  exact t (x i)
def affineDirection (S : Finset (V n)) (p : V n) (hp : p ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z ∈ S) : Submodule (ZMod 2) (V n) where
  carrier := {x | x+p ∈ S}
  zero_mem' := by simpa using hp
  add_mem' := by
    intro x y hx hy
    change x+p ∈ S at hx
    change y+p ∈ S at hy
    change x+y+p ∈ S
    have H := ht (x+p) hx (y+p) hy p hp
    have e : (x+p)+(y+p)+p = x+y+p := by
      calc
        (x+p)+(y+p)+p = (x+y+p)+(p+p) := by abel
        _ = x+y+p := by rw [add_self_cube, add_zero]
    rwa [e] at H
  smul_mem' := by
    intro c x hx
    change x+p ∈ S at hx
    change c • x + p ∈ S
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 c with h|h
    · simpa [h] using hp
    · simpa [h] using hx
theorem mem_affineDirection (S : Finset (V n)) (p x : V n) (hp : p ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z ∈ S) :
    x + p ∈ affineDirection S p hp ht ↔ x ∈ S := by
  change (x+p)+p ∈ S ↔ x ∈ S
  rw [add_assoc, add_self_cube, add_zero]

noncomputable def fiberKer
    {K : Type*} [Ring K] {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) (x : X) :
    {z : X // f z = f x} ≃ f.ker where
  toFun z := ⟨z.val - x, by simp [LinearMap.mem_ker, map_sub, z.property]⟩
  invFun z := ⟨z.val + x, by
    have h : f z.val = 0 := LinearMap.mem_ker.mp z.property
    simp [map_add, h]⟩
  left_inv z := Subtype.ext (sub_add_cancel z.val x)
  right_inv z := Subtype.ext (add_sub_cancel_right z.val x)
#print axioms mem_affineDirection
#print axioms fiberKer
theorem neg_cube (x : V n) : -x = x := by
  calc
    -x = -x + (x+x) := by rw [add_self_cube, add_zero]
    _ = x := by abel

theorem affine_quotient_fiber (S : Finset (V n)) (p x : V n) (hp : p ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z ∈ S) :
    (affineDirection S p hp ht).mkQ x = (affineDirection S p hp ht).mkQ p ↔ x ∈ S := by
  let L := affineDirection S p hp ht
  change L.mkQ x = L.mkQ p ↔ x ∈ S
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  rw [sub_eq_add_neg, neg_cube]
  exact mem_affineDirection S p x hp ht

noncomputable def pointsDirectionEquiv (S : Finset (V n)) (p : V n) (hp : p ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z ∈ S) :
    {x : V n // x ∈ S} ≃ affineDirection S p hp ht where
  toFun x := ⟨x.val+p,(mem_affineDirection S p x.val hp ht).2 x.property⟩
  invFun x := ⟨x.val+p,x.property⟩
  left_inv x := Subtype.ext (by change (x.val+p)+p=x.val; rw [add_assoc,add_self_cube,add_zero])
  right_inv x := Subtype.ext (by change (x.val+p)+p=x.val; rw [add_assoc,add_self_cube,add_zero])

theorem affineDirection_card (S : Finset (V n)) (p : V n) (hp : p ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z ∈ S) :
    Nat.card (affineDirection S p hp ht) = S.card := by
  classical
  calc
    Nat.card (affineDirection S p hp ht) = Nat.card {x : V n // x ∈ S} :=
      (Nat.card_congr (pointsDirectionEquiv S p hp ht)).symm
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
#print axioms affine_quotient_fiber
#print axioms affineDirection_card
end CubicAffineBridge
