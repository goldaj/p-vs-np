import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace SwitchCubeSmall
def f (x y z : ZMod 3) : ZMod 3 := 1 + x*x + y*y + z*z + x*y + x*z + y*z

abbrev q (x y z : Fin 3) : ZMod 3 := f x.val y.val z.val
abbrev qx (x y z : Fin 3) : ZMod 3 := f (-(x.val : ZMod 3)) y.val z.val
abbrev qy (x y z : Fin 3) : ZMod 3 := f x.val (-(y.val : ZMod 3)) z.val

theorem single_exact (x y z : Fin 3) :
    q x y z = 0 ↔ (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ ¬ (x = y ∧ y = z)) := by
  revert x y z
  decide

def valid (a b c : Fin 3) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
instance (a b c : Fin 3) : Decidable (valid a b c) := inferInstanceAs (Decidable (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0))

theorem pair_survives (a b c : Fin 3) :
    valid a b c →
      ((q a b c = 0 ∧ qx a b c = 0) ∨ (q a b c = 0 ∧ qy a b c = 0) ∨ (qx a b c = 0 ∧ qy a b c = 0)) := by
  revert a b c
  decide

theorem variant_valid (a b c : Fin 3) :
    (q a b c = 0 ∨ qx a b c = 0 ∨ qy a b c = 0) → valid a b c := by
  revert a b c
  decide

theorem two_quadrics_three_pieces (a b c d e g : Fin 3) :
    (valid a b c ∧ valid d e g) ↔
      ((q a b c = 0 ∧ q d e g = 0) ∨
       (qx a b c = 0 ∧ qx d e g = 0) ∨
       (qy a b c = 0 ∧ qy d e g = 0)) := by
  have ha := pair_survives a b c
  have hb := pair_survives d e g
  have hc := variant_valid a b c
  have hd := variant_valid d e g
  tauto
#print axioms single_exact
#print axioms two_quadrics_three_pieces
end SwitchCubeSmall
