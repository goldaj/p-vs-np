import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Projecting two integer states and testing membership in the rational span
of the forbidden tensors gives a single integer bilinear test on the
original states, simultaneously over any finite set of observations.
-/

namespace SpanReader
open Finset
noncomputable section

/-- A single functional avoids zero at every listed point outside D.
Adding a multiple of a new functional rules out at most one scalar at
each of the finitely many points where the new functional is nonzero. -/
theorem separate {E : Type} [AddCommGroup E] [Module ℚ E] (D : Submodule ℚ E)
    (s : Finset E) (outside : ∀ x ∈ s, x ∉ D) :
    ∃ f : E →ₗ[ℚ] ℚ, (∀ x ∈ D, f x = 0) ∧ ∀ x ∈ s, f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f, hf, hs⟩ := ih (fun z hz => outside z (mem_insert_of_mem hz))
    have ha : D.mkQ a ≠ 0 := by
      rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact outside a (mem_insert_self _ _)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ ha
    let g := l.comp D.mkQ
    have ga : g a ≠ 0 := hl
    let _ : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a s).image fun x => -f x / g x)
    refine ⟨f + t • g, ?_, ?_⟩
    · intro x hx
      have gx : g x = 0 := by
        change l (D.mkQ x) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D).mpr hx, map_zero]
      simp [hf x hx, gx]
    · intro x hx he
      change f x + t * g x = 0 at he
      by_cases gx : g x = 0
      · rcases mem_insert.mp hx with h | h
        · exact ga (h ▸ gx)
        · rw [gx, mul_zero, add_zero] at he
          exact hs x h he
      · apply ht
        refine mem_image.mpr ⟨x, hx, (div_eq_iff gx).mpr ?_⟩
        exact (eq_neg_of_add_eq_zero_right he).symm

/-- Clear all denominators with the same positive integer. -/
theorem clearDen {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ (d : ℕ) (g : ι → ℤ), d ≠ 0 ∧ ∀ i, (g i : ℚ) = (d : ℚ) * f i := by
  classical
  let d := ∏ i, (f i).den
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (f i).den_nz
  have dvd (i : ι) : (f i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
  choose h hh using dvd
  refine ⟨d, fun i => (h i : ℤ) * (f i).num, hd, ?_⟩
  intro i
  rw [Int.cast_mul, Int.cast_natCast, hh i, Nat.cast_mul, mul_comm ((f i).den : ℚ),
    mul_assoc, Rat.den_mul_eq_num]

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev L := Option I × Bool
abbrev Grid := I × I → ℚ

def proj (p : V) (i : I) (x : V) (a : I) := p i * x a - p a * x i

def tensor (p q : V) (i j : I) (x y : V) (a : I × I) : ℚ :=
  ((proj p i x a.1 * proj q j y a.2 : ℤ) : ℚ)

def unitVec (a k : I) : ℤ := if a = k then 1 else 0

theorem proj_sum (p : V) (i : I) (x : V) (k : I) :
    (∑ a, (x a : ℚ) * proj p i (unitVec a) k) = (proj p i x k : ℚ) := by
  simp only [proj, unitVec, Int.cast_sub, Int.cast_mul, mul_sub, sum_sub_distrib,
    apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  ring

/-- Move the two projections into the coefficients of a bilinear form. -/
theorem expand (p q : V) (i j : I) (x y : V) :
    tensor p q i j x y = ∑ a, ∑ b,
      ((x a : ℚ) * y b) • tensor p q i j (unitVec a) (unitVec b) := by
  funext k
  let ev : Grid →ₗ[ℚ] ℚ := LinearMap.proj k
  change tensor p q i j x y k = ev (∑ a, ∑ b,
    ((x a : ℚ) * y b) • tensor p q i j (unitVec a) (unitVec b))
  calc
    _ = (∑ a, (x a : ℚ) * proj p i (unitVec a) k.1) *
        ∑ b, (y b : ℚ) * proj q j (unitVec b) k.2 := by
      rw [proj_sum, proj_sum, tensor, Int.cast_mul]
    _ = _ := by
      rw [sum_mul]
      simp only [mul_sum, map_sum, map_smul, smul_eq_mul]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      change _ = _ * (tensor p q i j (unitVec a) (unitVec b) k)
      rw [tensor, Int.cast_mul]
      ring

/-- The good observations may be an arbitrary finite sample. No rank or
cardinality assumption is needed on the subspace D. -/
theorem readout (p q : V) (i j : I) (D : Submodule ℚ Grid) (s : Finset Grid) :
    ∃ C : M, ∀ x y, tensor p q i j x y ∈ s →
      ((∑ a, ∑ b, C a b * x a * y b) ≠ 0 ↔ tensor p q i j x y ∉ D) := by
  classical
  obtain ⟨f, kill, live⟩ := separate D (s.filter fun z => z ∉ D)
    (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨d, g, hd, hg⟩ := clearDen
    (fun z : I × I => f (tensor p q i j (unitVec z.1) (unitVec z.2)))
  refine ⟨fun a b => g (a,b), ?_⟩
  intro x y he
  have eq : ((∑ a, ∑ b, g (a,b) * x a * y b : ℤ) : ℚ) =
      (d : ℚ) * f (tensor p q i j x y) := by
    rw [expand]
    simp only [Int.cast_sum, Int.cast_mul, map_sum, map_smul, smul_eq_mul, mul_sum, hg]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  rw [← Int.cast_ne_zero (α := ℚ), eq, mul_ne_zero_iff, and_iff_right (Nat.cast_ne_zero.mpr hd)]
  exact ⟨fun h hz => h (kill _ hz), fun h => live _ (mem_filter.mpr ⟨he, h⟩)⟩

/-- Enumerate words of length at most n for the finiteness argument only. -/
def words : ℕ → Finset (List L)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun a : L => (words n).image (List.cons a))

theorem mem_words (n : ℕ) (w : List L) (h : w.length ≤ n) : w ∈ words n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [words, this]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a t =>
      rw [words]
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨a, mem_univ _, mem_image.mpr ⟨t, ih t (Nat.le_of_succ_le_succ h), rfl⟩⟩)

def test (w : List L) := (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
def ok (w : List L) (c : I) := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
def cut (U W : List L → V) (c : I) (n : ℕ) :=
  ∃ (p q : V) (i j : I) (S : Finset (List L)),
    let v := fun w => tensor p q i j (U w) (W w)
    p i ≠ 0 ∧ q j ≠ 0 ∧ S.card = n ∧ (∀ w ∈ S, test w ∧ ¬ ok w c) ∧
      LinearIndependent ℚ (fun w : S => v w.val) ∧
      ∀ w, test w → (v w ∉ Submodule.span ℚ (Set.range fun u : S => v u.val) ↔ ok w c)

/-- Convert all three span tests to simultaneous integer readouts. -/
theorem scores (U W : List L → V) (n : I → ℕ) (h : ∀ c, cut U W c (n c)) :
    ∃ C : I → M, ∀ w, test w → ∀ c,
      ((∑ i, ∑ j, C c i j * U w i * W w j) ≠ 0 ↔ ok w c) := by
  classical
  have one (c) : ∃ C : M, ∀ w, test w →
      ((∑ i, ∑ j, C i j * U w i * W w j) ≠ 0 ↔ ok w c) := by
    obtain ⟨p, q, i, j, S, _, _, _, _, _, eval⟩ := h c
    let v := fun w => tensor p q i j (U w) (W w)
    obtain ⟨C, hC⟩ := readout p q i j (Submodule.span ℚ (Set.range fun u : S => v u.val))
      ((words 3).image v)
    exact ⟨C, fun w hw => (hC (U w) (W w)
      (mem_image.mpr ⟨w, mem_words 3 w hw.2, rfl⟩)).trans (eval w hw)⟩
  choose C hC using one
  exact ⟨C, fun w hw c => hC c w hw⟩


-- The two formulations of the fitted readers use the same seven equations.
def fit (A : L → M) (r p : Fin 3 → ℕ) :=
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j + (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

def N (A : L → M) (s : Bool) :=
  ∃ (u v a b a₀ a₁ b₀ b₁ : V) (h t₀ t₁ : ℤ), ∀ i j,
    let P := A (none,false) i j
    let z : I := if s then 0 else 2
    let d : I := if s then 2 else 0
    A (none,true) i j = P + u i * v j ∧
    A (some z,false) i j = P ∧
    A (some z,true) i j = P + u i * v j ∧
    A (some 1,false) i j = P + a i * b j ∧
    A (some 1,true) i j = A (some 1,false) i j + u i * (v j + h * b j) ∧
    A (some d,false) i j = P + (a₀ i * b₀ j + a₁ i * b₁ j) ∧
    A (some d,true) i j = A (some d,false) i j +
      (if s then u i else u i + (t₀ * a₀ i + t₁ * a₁ i)) *
      (if s then v j + (t₀ * b₀ j + t₁ * b₁ j) else v j)

def run (A : L → M) (x : V) (w : List L) :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem normalize (A : L → M) (s : Bool)
    (h : fit A (if s then ![0,1,2] else ![2,1,0]) (if s then ![0,1,2] else ![0,1,0])) :
    N A s := by
  obtain ⟨u, v, blank, rest⟩ := h
  obtain ⟨a, b, t, middle⟩ := rest 1
  obtain ⟨r, l, w, left⟩ := rest 0
  obtain ⟨r', l', w', right⟩ := rest 2
  cases s
  · refine ⟨u,v,a 0,b 0,r 0,r 1,l 0,l 1,t 0,w 0,w 1, ?_⟩
    intro i j
    specialize left i j
    specialize middle i j
    specialize right i j
    simp [Fin.sum_univ_two] at left middle right
    exact ⟨blank i j, right.1, by have eq := right.2; rw [right.1] at eq; exact eq,
      middle.1, middle.2, left.1, left.2⟩
  · refine ⟨u,v,a 0,b 0,r' 0,r' 1,l' 0,l' 1,t 0,w' 0,w' 1, ?_⟩
    intro i j
    specialize left i j
    specialize middle i j
    specialize right i j
    simp [Fin.sum_univ_two] at left middle right
    exact ⟨blank i j, left.1, by have eq := left.2; rw [left.1] at eq; exact eq,
      middle.1, middle.2, right.1, right.2⟩

def mv (A : M) (x : V) (i : I) := ∑ j, A i j * x j

def score (C : M) (x y : V) := ∑ i, ∑ j, C i j * x i * y j

/-- A rank-one update of the second matrix changes the score by a
product of two scalars, one from each incoming state. -/
theorem rankStep (A B D : M) (u v : V)
    (h : ∀ i j, D i j = B i j + u i * v j)
    (R : V → V → ℤ)
    (lin : ∀ x y t s, R x (fun i => y i + t i * s) = R x y + R x t * s)
    (x y : V) :
    R (mv A x) (mv D y) - R (mv A x) (mv B y) =
      R (mv A x) u * ∑ j, v j * y j := by
  have act : mv D y = fun i => mv B y i + u i * ∑ j, v j * y j := by
    funext i
    simp only [mv, h, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [act, lin, add_sub_cancel_left]

/-- If the left blank is inactive, the c transition coincides with
that blank in both modes. The other reader has an inactive kept d.
With prefixes blank, skipped c and kept d, the rank-one changes would
be zero, nonzero and nonzero with one shared factor in each direction. -/
theorem activity (A B : L → M) (x y : V) (c d : I) (ne : c ≠ d)
    (keep : A (some c,false) = A (none,false))
    (skip : A (some c,true) = A (none,true))
    (other : B (some d,false) = B (none,false))
    (u v : V) (update : ∀ i j, B (some c,true) i j = B (some c,false) i j + u i * v j)
    (R : V → V → ℤ)
    (lin : ∀ x y t s, R x (fun i => y i + t i * s) = R x y + R x t * s)
    (ev : ∀ w, test w → (R (run A x w) (run B y w) ≠ 0 ↔ ok w d)) :
    A (none,true) ≠ A (none,false) := by
  intro off
  let k : L := (some c,false)
  let t : L := (some c,true)
  let z : L := (none,false)
  let h : L := (some d,false)
  have kt : A t = A z := skip.trans off
  let delta := fun e : L => R (run A x [e,t]) (run B y [e,t]) -
    R (run A x [e,k]) (run B y [e,k])
  let a := fun e => R (mv (A z) (mv (A e) x)) u
  let b := fun e => ∑ j, v j * mv (B e) y j
  have diff (e : L) : delta e = a e * b e := by
    change R (mv (A t) (mv (A e) x)) (mv (B t) (mv (B e) y)) -
      R (mv (A k) (mv (A e) x)) (mv (B k) (mv (B e) y)) = _
    rw [kt, show A k = A z from keep]
    exact rankStep (A z) (B k) (B t) u v update R lin _ _
  have dead (e : L) : R (run A x [e,k]) (run B y [e,k]) = 0 := by
    apply not_ne_iff.mp
    rw [ev _ (by cases e with | mk o b => cases o <;> simp [test, k])]
    exact fun q => (q k (by simp)).elim (by simp [k]) (fun v => ne (Option.some.inj v))
  have dz : delta z = 0 := by
    unfold delta
    rw [dead, sub_zero]
    apply not_ne_iff.mp
    rw [ev _ (by simp [test, z, t])]
    simp [ok, z]
  have dt : delta t ≠ 0 := by
    unfold delta
    rw [dead, sub_zero, ev _ (by simp [test, t])]
    simp [ok, t]
  have dh : delta h ≠ 0 := by
    unfold delta
    rw [dead, sub_zero, ev _ (by simp [test, t, h])]
    simp [ok, t, h]
  rw [diff] at dz dt dh
  have atz : a t = a z := by unfold a; rw [kt]
  have bhz : b h = b z := by unfold b; rw [show B h = B z from other]
  rw [atz] at dt
  rw [bhz] at dh
  exact (mul_ne_zero (left_ne_zero_of_mul dt) (right_ne_zero_of_mul dh)) dz

/-- The nondegeneracy needed to invoke the short-list theorem follows
already from the tests of length two. -/
theorem active (A B : L → M) (x y : V) (C : I → M)
    (hA : N A false) (hB : N B true)
    (ev : ∀ w, test w → ∀ c, score (C c) (run A x w) (run B y w) ≠ 0 ↔ ok w c) :
    A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false) := by
  obtain ⟨u,v,_,_,a,b,_,_,_,s,t,ha⟩ := hA
  obtain ⟨u',v',_,_,_,_,a',b',_,s',t',hb⟩ := hB
  have ka : A (some 2,false) = A (none,false) := by
    funext i j
    exact (ha i j).2.1
  have sa : A (some 2,true) = A (none,true) := by
    funext i j
    exact (ha i j).2.2.1.trans (ha i j).1.symm
  have kb : B (some 0,false) = B (none,false) := by
    funext i j
    exact (hb i j).2.1
  have sb : B (some 0,true) = B (none,true) := by
    funext i j
    exact (hb i j).2.2.1.trans (hb i j).1.symm
  constructor
  · refine activity A B x y 2 0 (by decide) ka sa kb u'
      (fun j => v' j + (s' * a' j + t' * b' j))
      (fun i j => (hb i j).2.2.2.2.2.2) (score (C 0)) ?_ (fun w h => ev w h 0)
    intro l r k z
    simp only [score, mul_add, sum_add_distrib, sum_mul, mul_assoc]
  · refine activity B A y x 0 2 (by decide) kb sb ka
      (fun i => u i + (s * a i + t * b i)) v
      (fun i j => (ha i j).2.2.2.2.2.2) (fun l r => score (C 2) r l) ?_ (fun w h => ev w h 2)
    intro l r k z
    simp only [score, mul_add, add_mul, sum_add_distrib, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

/-- This is the type of the checked obstruction on og-9d42fc36a882,
factored through the definitions above. -/
def ShortExclusion : Prop :=
  ¬ ∃ (A B : L → M) (x y : V) (C : I → M),
    N A false ∧ N B true ∧
    (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : I,
        score (C c) (run A x w) (run B y w) ≠ 0 ↔ ok w c) ∧
    A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false)

/-- Conditional transfer for every count vector and both unrestricted
initial states. The one external result is explicit in the type. -/
theorem transfer (short : ShortExclusion)
    (A B : L → M) (x y : V) (ha : fit A ![2,1,0] ![0,1,0])
    (hb : fit B ![0,1,2] ![0,1,2]) (n : I → ℕ) :
    ¬ ∀ c, cut (run A x) (run B y) c (n c) := by
  intro valid
  have na := normalize A false ha
  have nb := normalize B true hb
  obtain ⟨C, hC⟩ := scores _ _ _ valid
  apply short
  refine ⟨A,B,x,y,C,na,nb,?_,active A B x y C na nb hC⟩
  intro w blank len
  exact hC w ⟨blank, len.elim (fun h => Nat.le.step h) (fun h => h.1.le)⟩

/-- Interface check against the two published statements. The input is
og-9d42fc36a882. The conclusion is og-f4cb5f768367 with its exact tests.
Both types are spelled out so the reductions can be checked locally. -/
theorem layout8 :
    (let I := Fin 3
     let V := I → ℤ
     let M := I → I → ℤ
     let L := Option I × Bool
     let N := fun (A : L → M) (s : Bool) =>
       ∃ (u v a b a₀ a₁ b₀ b₁ : V) (h t₀ t₁ : ℤ), ∀ i j,
         let P := A (none,false) i j
         let z : I := if s then 0 else 2
         let d : I := if s then 2 else 0
         A (none,true) i j = P + u i * v j ∧
         A (some z,false) i j = P ∧
         A (some z,true) i j = P + u i * v j ∧
         A (some 1,false) i j = P + a i * b j ∧
         A (some 1,true) i j = A (some 1,false) i j + u i * (v j + h * b j) ∧
         A (some d,false) i j = P + (a₀ i * b₀ j + a₁ i * b₁ j) ∧
         A (some d,true) i j = A (some d,false) i j +
           (if s then u i else u i + (t₀ * a₀ i + t₁ * a₁ i)) *
           (if s then v j + (t₀ * b₀ j + t₁ * b₁ j) else v j)
     let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
     ¬ ∃ (A B : L → M) (x y : V) (C : I → M),
       N A false ∧ N B true ∧ (
       ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : I,
         ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
       A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false)) →
    (let I := Fin 3;
     let V := I → ℤ;
     let M := I → I → ℤ;
     let L := Option (Fin 3) × Bool;
     let fit := fun (A : L → M) (r p : Fin 3 → ℕ) => ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧ ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j, A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧ A (some c,true) i j = A (some c,false) i j + (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) * (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0);
     let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x;
     let proj := fun (p : V) (i : I) (x : V) (a : I) => p i*x a - p a*x i;
     let test := fun w : List L => (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3;
     let ok := fun (w : List L) (c : I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c;
     let cut := fun (U W : List L → V) (c : I) (n : ℕ) => ∃ (p q : V) (i j : I) (S : Finset (List L)), let v := fun (w : List L) (a : I × I) => ((proj p i (U w) a.1 * proj q j (W w) a.2 : ℤ) : ℚ); p i ≠ 0 ∧ q j ≠ 0 ∧ S.card = n ∧ (∀ w ∈ S, test w ∧ ¬ ok w c) ∧ LinearIndependent ℚ (fun w : S => v w.val) ∧ ∀ w, test w → (v w ∉ Submodule.span ℚ (Set.range fun u : S => v u.val) ↔ ok w c);
     ∀ (A B : L → M) (x y : V), ¬ (x 1 = 0) → ¬(x 0 = 0) → fit A ![2,1,0] ![0,1,0] → fit B ![0,1,2] ![0,1,2] → ∀ n : I → ℕ, n 0 = 0 → n 1 = 3 → n 2 = 2 → ¬ (∀ c, cut (run A x) (run B y) c (n c))) := by
  exact fun short A B x y _ _ ha hb n _ _ _ => transfer short A B x y ha hb n

end
end SpanReader
