import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem OG.Sa68d2c1d7fdf4201d19e3f979605a253 : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (P X U L Q Y T W : V) (A G K R : M) (D E : V → V → Prop), D P Q → (∀ u v, D u v → u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 ∧ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 ∧ D (G u) (R v) ∧ E (A u) (K v)) → (∀ u v, E u v → u 0 * v 0 = 0 ∧ u 2 * v 2 = 0 ∧ u 1 ≠ 0 ∧ v 1 ≠ 0 ∧ E (A u) (K v) ∧ E (G u) (R v)) → A P = X → A X = U → G X = L → K Q = Y → K Y = T → R Y = W → X 2 = 0 → U 2 = 0 → X 0 * U 1 ≠ X 1 * U 0 → U 0 ≠ 0 → L 0 = 0 → L 2 ≠ 0 → Y 0 = 0 → Y 2 = 0 → T 0 = 0 → T 2 ≠ 0 → W 0 ≠ 0 → W 2 = 0 → U 0 • G U = G U 0 • U → G U 0 ≠ 0 → T 2 • R T = R T 2 • T → R T 2 ≠ 0 → A U 2 ≠ 0 → (∀ u v i j, (G u i - A u i) * (G v j - A v j) = (G u j - A u j) * (G v i - A v i)) → (∀ u v i j, (R u i - K u i) * (R v j - K v j) = (R u j - K u j) * (R v i - K v i)) → U 0 • A U = G U 0 • L ∧ T 2 • K T = R T 2 • W ∧ (∀ v : V, (∀ i, A v i = 0) → ∀ i, v i = 0) ∧ (∀ v : V, (∀ i, K v i = 0) → ∀ i, v i = 0) ∧ A L 0 = 0 ∧ T 2 * K W 0 = R T 2 * W 0 ∧ ((U 0 * A L 2 = G U 0 * L 2 ∧ K W 2 = 0) ∨ (A L 2 = 0 ∧ K W 2 ≠ 0 ∧ K (R Q) 2 = 0)) := by
  intro V M P X U L Q Y T W A G K R D E dp ds es
    ap ax gx kq ky ry x2 u2 xu u0 l0 l2 y0 y2 t0 t2 w0 w2
    gu gu0 rt rt2 au2 ga rk

  have valS (a : ℤ) (x : V) (t : Fin 3) : (a • x) t = a * x t := rfl
  have valA (x y : V) (t : Fin 3) : (x + y) t = x t + y t := rfl
  have valD (x y : V) (t : Fin 3) : (x - y) t = x t - y t := rfl

  -- A triple with one pivot off a coordinate plane and a nonzero
  -- minor in that plane spans every vector after integer scaling.
  have span3 (p x u v : V) (i j k : Fin 3)
      (cover : ∀ t : Fin 3, t = i ∨ t = j ∨ t = k)
      (pk : p k ≠ 0) (xk : x k = 0) (uk : u k = 0)
      (minor : x i * u j ≠ x j * u i) :
      ∃ d a b c : ℤ, d ≠ 0 ∧ d • v = a • p + b • x + c • u := by
    let m := x i * u j - x j * u i
    let z := p k • v - v k • p
    refine ⟨m * p k, m * v k, z i * u j - z j * u i,
      x i * z j - x j * z i, mul_ne_zero (sub_ne_zero.mpr minor) pk, ?_⟩
    funext t
    rcases cover t with rfl | rfl | rfl
    · simp only [m, z, valS, valA, valD]
      ring
    · simp only [m, z, valS, valA, valD]
      ring
    · simp only [m, z, valS, valA, valD, xk, uk]
      ring

  -- The images x, u, B u have independent pivots as well.
  have kernel (B : M) (p x u : V) (i j k : Fin 3)
      (cover : ∀ t : Fin 3, t = i ∨ t = j ∨ t = k)
      (pk : p k ≠ 0) (xk : x k = 0) (uk : u k = 0)
      (minor : x i * u j ≠ x j * u i)
      (bp : B p = x) (bx : B x = u) (bu : B u k ≠ 0) :
      ∀ v : V, (∀ t, B v t = 0) → ∀ t, v t = 0 := by
    intro v hv t
    obtain ⟨d,a,b,c,hd,expansion⟩ := span3 p x u v i j k cover pk xk uk minor
    have mapped := congrArg B expansion
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul, bp, bx] at mapped
    have e (s : Fin 3) : a * x s + b * u s + c * B u s = 0 := by
      simpa only [valS, valA, hv, mul_zero] using
        (congrFun mapped s).symm
    have cz : c = 0 := by
      have h := e k
      simp only [xk, uk, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right bu
    have ei := e i
    have ej := e j
    rw [cz, zero_mul, add_zero] at ei ej
    have hm := sub_ne_zero.mpr minor
    have az : a = 0 := by
      have h : a * (x i * u j - x j * u i) = 0 := by
        linear_combination u j * ei - u i * ej
      exact (mul_eq_zero.mp h).resolve_right hm
    have bz : b = 0 := by
      have h : b * (x i * u j - x j * u i) = 0 := by
        linear_combination x i * ej - x j * ei
      exact (mul_eq_zero.mp h).resolve_right hm
    have h : d * v t = 0 := by
      simpa only [valS, valA, az, bz, cz, zero_mul,
        zero_add] using congrFun expansion t
    exact (mul_eq_zero.mp h).resolve_left hd

  -- The vanishing minor of C-B transports the given eigenvector relation.
  have pin (B C : M) (x u l : V) (i : Fin 3)
      (bx : B x = u) (cx : C x = l) (li : l i = 0) (bi : B u i = 0)
      (eigen : u i • C u = C u i • u)
      (rank : ∀ v w s t, (C v s - B v s) * (C w t - B w t) =
        (C v t - B v t) * (C w s - B w s)) :
      u i • B u = C u i • l := by
    funext j
    have h := rank u x j i
    rw [cx, bx, li, bi] at h
    have e := congrFun eigen j
    simp only [valS] at e ⊢
    linear_combination h + e

  -- Expand the next mixed state using the same two-column minor.
  have advance (B C : M) (p x u l : V) (k : Fin 3)
      (bp : B p = x) (bx : B x = u) (cx : C x = l)
      (xk : x k = 0) (uk : u k = 0)
      (rank : ∀ v w s t, (C v s - B v s) * (C w t - B w t) =
        (C v t - B v t) * (C w s - B w s)) (j : Fin 3) :
      l k * B (C p) j = l k * u j + C p k * (B l j - B u j) := by
    have rel : l k • C p = l k • x + C p k • (l - u) := by
      funext t
      have h := rank p x t k
      rw [bp, bx, cx, xk, uk] at h
      simp only [valS, valA, valD]
      linear_combination h
    have mapped := congrArg B rel
    rw [map_smul, map_add, map_smul, map_smul, map_sub, bx] at mapped
    simpa only [valS, valA, valD] using
      congrFun mapped j

  obtain ⟨_,_,p2,q0,_,q2,dgr,exy⟩ := ds P Q dp
  rw [ap, kq] at exy
  obtain ⟨_,_,gp2,rq0,_,_,_,egr⟩ := ds _ _ dgr
  obtain ⟨_,_,_,y1,eut,elw⟩ := es X Y exy
  rw [ax, ky] at eut
  rw [gx, ry] at elw
  have ea := (es U T eut).2.2.2.2.1
  have kt2 : K T 2 = 0 := (mul_eq_zero.mp (es _ _ ea).2.1).resolve_left au2
  have kt := pin K R Y T W 2 ky ry w2 kt2 rt rk
  have kt0 : K T 0 ≠ 0 := by
    have e := congrFun kt 0
    simp only [valS] at e
    intro h
    rw [h, mul_zero] at e
    exact mul_ne_zero rt2 w0 e.symm
  have au0 : A U 0 = 0 := (mul_eq_zero.mp (es _ _ ea).1).resolve_right kt0
  have au := pin A G X U L 0 ax gx l0 au0 gu ga

  have yt : Y 1 * T 2 ≠ Y 2 * T 1 := by
    rw [y2, zero_mul]
    exact mul_ne_zero y1 t2
  have left := kernel A P X U 0 1 2 (by decide) p2 x2 u2 xu ap ax au2
  have right := kernel K Q Y T 1 2 0 (by decide) q0 y0 t0 yt kq ky kt0

  -- If K W misses coordinate zero, the entire row of K vanishes,
  -- since Q, W, Y span after clearing the same minor.
  have kw0 : K W 0 ≠ 0 := by
    intro hw
    have wy : W 0 * Y 1 ≠ W 1 * Y 0 := by
      rw [y0, mul_zero]
      exact mul_ne_zero w0 y1
    obtain ⟨d,a,b,c,hd,expansion⟩ :=
      span3 Q W Y T 0 1 2 (by decide) q2 w2 y2 wy
    have mapped := congrArg K expansion
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul, kq, ky] at mapped
    have h : d * K T 0 = 0 := by
      simpa only [valS, valA, y0, hw, t0,
        mul_zero, zero_add] using congrFun mapped 0
    exact mul_ne_zero hd kt0 h

  have ealt := (es L W elw).2.2.2.2.1
  obtain ⟨e0,e2,_⟩ := es _ _ ealt
  have al0 : A L 0 = 0 := (mul_eq_zero.mp e0).resolve_right kw0
  have ag := advance A G P X U L 2 ap ax gx x2 u2 ga
  have kr := advance K R Q Y T W 0 kq ky ry y0 t0 rk
  have ag0 : A (G P) 0 = U 0 := by
    have h := ag 0
    rw [al0, au0, sub_zero, mul_zero, add_zero] at h
    exact mul_left_cancel₀ l2 h
  obtain ⟨gr0,gr2,_⟩ := es _ _ egr
  rw [ag0] at gr0
  have kr0 : K (R Q) 0 = 0 := (mul_eq_zero.mp gr0).resolve_left u0
  have kw : K W 0 = K T 0 := by
    have h := kr 0
    rw [kr0, t0, mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left rq0)
  have wscale : T 2 * K W 0 = R T 2 * W 0 := by
    rw [kw]
    exact congrFun kt 0

  -- The product at the third coordinate leaves exactly the stated split.
  refine ⟨au, kt, left, right, al0, wscale, ?_⟩
  have al_eq (z : A (G P) 2 = 0) : A L 2 = A U 2 := by
    have h := ag 2
    rw [z, u2, mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left gp2)
  by_cases z : K W 2 = 0
  · have eq : K (R Q) 2 = T 2 := by
      have h := kr 2
      rw [z, kt2, sub_zero, mul_zero, add_zero] at h
      exact mul_left_cancel₀ w0 h
    rw [eq] at gr2
    have ha := al_eq ((mul_eq_zero.mp gr2).resolve_right t2)
    left
    refine ⟨?_, z⟩
    rw [ha]
    exact congrFun au 2
  · have h := (mul_eq_zero.mp e2).resolve_right z
    have nz : A (G P) 2 ≠ 0 := fun a => au2 ((al_eq a).symm.trans h)
    exact Or.inr ⟨h, z, (mul_eq_zero.mp gr2).resolve_left nz⟩
