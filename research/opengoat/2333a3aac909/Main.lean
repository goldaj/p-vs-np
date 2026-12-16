import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring

theorem OG.S7af9a525b5707ccb9359d3deda9452ec : ∀ (m : ℕ) (F : (Fin m → ZMod 2) → ZMod 2) (k : ZMod 2) (l : Fin m → ZMod 2) (q : Fin m → Fin m → ZMod 2) (A C B D X Y U V : Fin m → ZMod 2), (∀ w, F w = k + (∑ i, l i * w i) + ∑ i, ∑ j, q i j * w i * w j) → (∀ s : Fin 4 → ZMod 2, F (fun i ↦ s 0 * A i + s 1 * C i + s 2 * B i + s 3 * D i + s 0 * s 2 * X i + s 1 * s 3 * Y i + s 0 * s 3 * U i + s 1 * s 2 * V i) = 0) → F (X+Y) + F X + F Y = F (U+V) + F U + F V := by
  intro m F k l q A C B D X Y U V hF hgraph
  -- The second difference is independent of the base point.
  let P (x y : Fin m → ZMod 2) :=
    ∑ i, ∑ j, (q i j * x i * y j + q i j * y i * x j)
  have second (w x y : Fin m → ZMod 2) :
      F (w+x+y) - F (w+x) - F (w+y) + F w = P x y := by
    simp only [hF, P, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring

  -- Hold the last two bits fixed. The first two bits trace a parallelogram.
  have face (r t : ZMod 2) :
      P (fun i => A i + r * X i + t * U i) (fun i => C i + t * Y i + r * V i) = 0 := by
    let w := fun i => r * B i + t * D i
    let x := fun i => A i + r * X i + t * U i
    let y := fun i => C i + t * Y i + r * V i
    have corner (a c : ZMod 2) : F (fun i => w i + a * x i + c * y i) = 0 := by
      let s : Fin 4 → ZMod 2 :=
        fun i => if i = 0 then a else if i = 1 then c else if i = 2 then r else t
      refine Eq.trans (congrArg F ?_) (hgraph s)
      funext i
      have ha : s 0 = a := rfl
      have hc : s 1 = c := rfl
      have hr : s 2 = r := rfl
      have ht : s 3 = t := rfl
      simp only [ha, hc, hr, ht, w, x, y]
      ring
    have h00 := corner 0 0
    have h10 := corner 1 0
    have h01 := corner 0 1
    have h11 := corner 1 1
    simp only [zero_mul, one_mul, add_zero] at h00 h10 h01 h11
    change F w = 0 at h00
    change F (w+x) = 0 at h10
    change F (w+y) = 0 at h01
    change F (w+x+y) = 0 at h11
    change P x y = 0
    rw [← second w x y, h11, h10, h01, h00]
    simp

  -- Take the mixed difference of the four face identities.
  have mixed :
      P (A+X+U) (C+Y+V) - P (A+X) (C+V) - P (A+U) (C+Y) + P A C =
      P X Y + P U V := by
    simp only [P, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  have f00 := face 0 0
  have f10 := face 1 0
  have f01 := face 0 1
  have f11 := face 1 1
  simp only [zero_mul, one_mul, add_zero] at f00 f10 f01 f11
  change P A C = 0 at f00
  change P (A+X) (C+V) = 0 at f10
  change P (A+U) (C+Y) = 0 at f01
  change P (A+X+U) (C+Y+V) = 0 at f11
  have cancel : P X Y + P U V = 0 := by
    rw [← mixed, f11, f10, f01, f00]
    simp

  -- In characteristic two the two polar values agree. The constants cancel.
  have neg : ∀ z : ZMod 2, -z = z := by decide
  have same : P X Y = P U V := by
    calc
      P X Y = -P U V := eq_neg_of_add_eq_zero_left cancel
      _ = P U V := neg _
  rw [← second 0 X Y, ← second 0 U V] at same
  simp only [zero_add, sub_eq_add_neg, neg] at same
  exact add_right_cancel same
