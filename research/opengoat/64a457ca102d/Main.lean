import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

namespace TwoStarts

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev W := (I × I) → ℤ

def act (A : M) (x : V) (i : I) := ∑ j, A i j * x j

def tensor (x y : V) : W := fun p => x p.1 * y p.2

def score (F : M) : W →ₗ[ℤ] ℤ where
  toFun v := ∑ i, ∑ j, F i j * v (i,j)
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Apply B to the rows and A to the columns. -/
def update (A B : M) : W →ₗ[ℤ] W where
  toFun v p := ∑ i, A p.1 i * (∑ j, B p.2 j * v (i,j))
  map_add' v w := by
    funext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' t v := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem on_tensor (A B : M) (x y : V) :
    update A B (tensor x y) = tensor (act A x) (act B y) := by
  funext p
  change (∑ i, A p.1 i * (∑ j, B p.2 j * (x i * y j))) =
    (∑ i, A p.1 i * x i) * (∑ j, B p.2 j * y j)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

def Trivial (A : M) : Prop := ∀ x : V, (∀ i, act A x i = 0) → x = 0

/-- A zero output first kills every intermediate column, then every row. -/
theorem cancel {A B : M} (ha : Trivial A) (hb : Trivial B)
    (v : W) (h : update A B v = 0) : v = 0 := by
  have cols (j : I) : (fun i => act B (fun l => v (i,l)) j) = 0 := by
    apply ha
    intro i
    exact congrFun h (i,j)
  have rows (i : I) : (fun j => v (i,j)) = 0 := by
    apply hb
    intro j
    exact congrFun (cols j) i
  funext p
  exact congrFun (rows p.1) p.2


/-- The two tests read the first coefficients of a relation.
    All later terms share an update that can then be cancelled. -/
theorem peel (T : W →ₗ[ℤ] W) (f : Fin 2 → W →ₗ[ℤ] ℤ)
    (v : ℕ → Fin 2 → W)
    (reg : ∀ w, T w = 0 → w = 0)
    (step : ∀ i c, v (i+1) c = T (v i c))
    (diag : ∀ c, f c (v 0 c) ≠ 0)
    (off : ∀ c j, j ≠ c → f c (v 0 j) = 0)
    (n : ℕ) (quiet : ∀ i, i+1 < n → ∀ c j, f c (v (i+1) j) = 0)
    (a : Fin n → Fin 2 → ℤ)
    (rel : (∑ i, ∑ j, a i j • v i.val j) = 0) : ∀ i j, a i j = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at rel
    have first (c : Fin 2) : a 0 c = 0 := by
      have h := congrArg (f c) rel
      simp only [map_add, map_zero, map_sum, map_smul, Fin.val_zero,
        Fin.val_succ, smul_eq_mul] at h
      have tail : (∑ i : Fin n, ∑ j, a i.succ j * f c (v (i.val+1) j)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        rw [quiet i.val (by omega) c j, mul_zero]
      rw [tail, add_zero, Finset.sum_eq_single c] at h
      · exact (mul_eq_zero.mp h).resolve_right (diag c)
      · intro j _ hj
        rw [off c j hj, mul_zero]
      · simp
    have next : (∑ i : Fin n, ∑ j, a i.succ j • v i.val j) = 0 := by
      apply reg
      simp only [Fin.val_zero, Fin.val_succ, first, zero_smul, Finset.sum_const_zero,
        zero_add, step] at rel
      simpa only [map_sum, map_smul] using rel
    have rest := ih (fun i hi => quiet i (by omega)) (fun i => a i.succ) next
    intro i
    cases i using Fin.cases with
    | zero => exact first
    | succ i => exact rest i

theorem obstruction (T : W →ₗ[ℤ] W) (f : Fin 2 → W →ₗ[ℤ] ℤ)
    (v : ℕ → Fin 2 → W)
    (reg : ∀ w, T w = 0 → w = 0)
    (step : ∀ i c, v (i+1) c = T (v i c))
    (diag : ∀ c, f c (v 0 c) ≠ 0)
    (off : ∀ c j, j ≠ c → f c (v 0 j) = 0)
    (quiet : ∀ i : ℕ, i+1 < 5 → ∀ c j, f c (v (i+1) j) = 0) :
    False := by
  have h : LinearIndependent ℤ (fun p : Fin 5 × Fin 2 => v p.1.val p.2) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a eq
    rw [Fintype.sum_prod_type] at eq
    intro p
    exact peel T f v reg step diag off 5 quiet (fun i j => a (i,j)) eq p.1 p.2
  have b := h.fintype_card_le_finrank
  simp [W, I] at b

def run (A : I → M) (x : V) (w : List I) := w.foldl (fun t e => act (A e) t) x

def word (j : ℕ) (b : Fin 2) := b.castSucc :: List.replicate j (2 : I)

theorem more (n : ℕ) : List.replicate (n+1) (2:I) = List.replicate n (2:I) ++ [2] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (2:I)) ih

theorem advance (A : I → M) (x : V) (j : ℕ) (b : Fin 2) :
    run A x (word (j+1) b) = act (A 2) (run A x (word j b)) := by
  have hw : word (j+1) b = word j b ++ [2] := congrArg (List.cons b.castSucc) (more j)
  rw [hw, run, List.foldl_append]
  rfl

end TwoStarts

open TwoStarts

theorem OG.S2e689298a34cb87a778c9d877fbf0ee9 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let act := fun (A : M) (x : V) (i : I) ↦ ∑ j, A i j * x j
let pair := fun (F : M) (x y : V) ↦ ∑ i, ∑ j, F i j * (x i * y j)
let back := fun (A B F : M) (i j : I) ↦ ∑ k, ∑ l, F k l * (A k i * B l j)
let rev := fun (A C : M) (d : ℤ) ↦ ∀ x : V, ∀ i, act C (act A x) i = d * x i
let run := fun (A : I → M) (x : V) (w : List I) ↦ w.foldl (fun t e ↦ act (A e) t) x
∀ (A B F : I → M) (x y : V),
 (∀ w : List I, w.length ≤ 5 → ∀ c : I,
 (pair (F c) (run A x w) (run B y w) ≠ 0 ↔ ∀ e ∈ w, e = c)) →
 ∃ z : V, (∃ i, z i ≠ 0) ∧ ((∀ i, act (A (2 : I)) z i = 0) ∨ (∀ i, act (B (2 : I)) z i = 0)) := by
  intro I V M act pair back rev run A B F x y fit
  by_contra deny
  have ha : TwoStarts.Trivial (A 2) := by
    intro z hz
    funext i
    by_contra hn
    exact deny ⟨z, ⟨i, hn⟩, Or.inl hz⟩
  have hb : TwoStarts.Trivial (B 2) := by
    intro z hz
    funext i
    by_contra hn
    exact deny ⟨z, ⟨i, hn⟩, Or.inr hz⟩
  let v (j : ℕ) (b : Fin 2) := tensor (run A x (word j b)) (run B y (word j b))
  let f (c : Fin 2) := score (F c.castSucc)
  have read (j : ℕ) (hj : j ≤ 4) (c b : Fin 2) :
      f c (v j b) ≠ 0 ↔ ∀ e ∈ word j b, e = c.castSucc :=
    fit (word j b) (by simp [word]; omega) c.castSucc
  refine obstruction (update (A 2) (B 2)) f v (cancel ha hb) ?_ ?_ ?_ ?_
  · intro j b
    change tensor (TwoStarts.run A x (word (j+1) b)) (TwoStarts.run B y (word (j+1) b)) = _
    rw [advance, advance]
    exact (on_tensor _ _ _ _).symm
  · intro c
    apply (read 0 (by decide) c c).mpr
    simp [word]
  · intro c j h
    by_contra hn
    have e := (read 0 (by decide) c j).mp hn j.castSucc (by simp [word])
    have he := congrArg (fun k : Fin 3 => k.val) e
    exact h (Fin.ext he)
  · intro i hi c j
    by_contra hn
    have mem : (2 : Fin 3) ∈ word (i+1) j := by simp [word, List.replicate_succ]
    have eq := (read (i+1) (by omega) c j).mp hn 2 mem
    have bad : ∀ c : Fin 2, (2:Fin 3) ≠ c.castSucc := by decide
    exact bad c eq
