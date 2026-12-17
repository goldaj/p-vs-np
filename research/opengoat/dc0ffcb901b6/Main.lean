import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

theorem OG.Sd4efe99e6dfcf2bff99697dd6d03dfae : let I := Fin 3
let E := I → ℚ
let V := Fin 9 → ℚ
let U := E →ₗ[ℚ] E
let J := V →ₗ[ℚ] V
let F := V →ₗ[ℚ] ℚ
let idx : (I × I) ≃ Fin 9 := finProdFinEquiv
let outer := fun (x y : E) (i : Fin 9) ↦ x (idx.symm i).1 * y (idx.symm i).2
let prodV := fun (b : Bool) (x y : E) ↦ if b then outer y x else outer x y
let tens := fun (b : Bool) (K : J) (A B : U) ↦ ∀ x y : E, K (prodV b x y) = prodV b (A x) (B y)
let r := fun A : U ↦ Module.finrank ℚ (LinearMap.range A)
let r9 := fun K : J ↦ Module.finrank ℚ (LinearMap.range K)
let dim := fun H : Submodule ℚ V ↦ Module.finrank ℚ H
let tri := fun (m : ℕ) (s : Fin m → V) (f : Fin m → F) ↦ ∀ j, f j (s j) ≠ 0 ∧ ∀ i : Fin m, i.val + 1 ≤ j.val → f j (s i) = 0
let nullAt := fun (H : Submodule ℚ V) (m : ℕ) (f : Fin m → F) ↦ H ⊓ ⨅ i, LinearMap.ker (f i)
let sliceV := fun (b : Bool) (D : Submodule ℚ E) ↦ Submodule.span ℚ (Set.range (fun z : D × E ↦ prodV b z.1.val z.2))
let earlier := fun (m : ℕ) (s : Fin m → V) (i : Fin m) ↦ Submodule.span ℚ (Set.range (fun j : {j : Fin m // j.val + 1 ≤ i.val} ↦ s j.val))
let priorSpan := fun (m : ℕ) (u : Fin m → E) (i : Fin m) ↦ Submodule.span ℚ (Set.range (fun j : {j : Fin m // j.val + 1 ≤ i.val} ↦ u j.val))
let joint := fun (m : ℕ) (s w : Fin m → V) ↦ Submodule.span ℚ (Set.range s) ⊔ Submodule.span ℚ (Set.range w)
let quiet := fun (m : ℕ) (w : Fin m → V) (f : Fin m → F) ↦ ∀ i j : Fin m, i.val ≤ j.val → f j (w i) = 0
let linesUp := fun (b : Bool) (m : ℕ) (s w : Fin m → V) (u : Fin m → E) ↦ ∀ i, ∃ v z : E, s i = prodV b (u i) v ∧ w i = prodV b (u i) z ∧ w i ≠ 0
let residuals := fun (m : ℕ) (s w z : Fin m → V) (f : Fin m → F) ↦ ∀ i, w i - z i ∈ earlier m s i ∧ ∀ j, f j (z i) = 0
let sizeU := fun (m : ℕ) (u : Fin m → E) ↦ Module.finrank ℚ (Submodule.span ℚ (Set.range u));

∀ (b : Bool) (m : ℕ) (s w : Fin m → V) (u : Fin m → E), linesUp b m s w u → ∀ f : Fin m → F, tri m s f → quiet m w f → ∀ H : Submodule ℚ V, (∀ i, s i ∈ H ∧ w i ∈ H) → 3 * m ≤ 2 * dim H := by
  intro I E V U J F idx outer prodV tens r r9 dim tri nullAt sliceV
    earlier priorSpan joint quiet linesUp residuals sizeU
    b m s w u align f triangular silent H inside

  let A (k : ℕ) := Submodule.span ℚ {x : E | ∃ i : Fin m, i.val < k ∧ u i = x}
  let B (k : ℕ) := Submodule.span ℚ
    {x : V | ∃ i : Fin m, i.val < k ∧ (s i = x ∨ w i = x)}
  have first (i : Fin m) {k : ℕ} (h : i.val < k) : u i ∈ A k :=
    Submodule.subset_span (show u i ∈ {x : E | ∃ j : Fin m, j.val < k ∧ u j = x}
      from ⟨i,h,rfl⟩)

  -- A slice recovers a scalar multiple of the shared first factor.
  let read (j : I) : V →ₗ[ℚ] E :=
    { toFun := fun x a => if b then x (idx (j,a)) else x (idx (a,j))
      map_add' := by intro x y; funext a; cases b <;> rfl
      map_smul' := by intro t x; funext a; cases b <;> rfl }
  have extract (j : I) (y z : E) : read j (prodV b y z) = z j • y := by
    funext a
    change (read j (prodV b y z)) a = z j * y a
    cases b <;> simp [read, prodV, outer, mul_comm]
  have slices (j : I) (k : ℕ) : B k ≤ (A k).comap (read j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,hx⟩
    obtain ⟨v,z,hv,hz,_⟩ := align i
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases hx with rfl | rfl
    · rw [hv, extract]
      exact (A k).smul_mem _ (first i hi)
    · rw [hz, extract]
      exact (A k).smul_mem _ (first i hi)
  have fresh (i : Fin m) {k : ℕ} (h : u i ∉ A k) : w i ∉ B k := by
    intro hw
    obtain ⟨v,z,_,hz,ne⟩ := align i
    obtain ⟨j,hj⟩ : ∃ j : I, z j ≠ 0 := by
      by_contra hn
      have zero : z = 0 := funext (fun j => by
        by_contra hj
        exact hn ⟨j,hj⟩)
      apply ne
      rw [hz, zero]
      funext t
      have zeroAt (q : I) : (0 : E) q = 0 := rfl
      change prodV b (u i) (0 : E) t = (0 : ℚ)
      cases b <;> simp [prodV, outer, zeroAt]
    have mem : read j (w i) ∈ A k := slices j k hw
    rw [hz, extract] at mem
    have mem' := (A k).smul_mem (z j)⁻¹ mem
    rw [inv_smul_smul₀ hj] at mem'
    exact h mem'

  -- Each stage contributes the triangular pivot s_i, plus w_i
  -- whenever the first-factor space grows.
  have grow (k : ℕ) (hk : k ≤ m) :
      k + Module.finrank ℚ (A k) ≤ Module.finrank ℚ (B k) := by
    induction k with
    | zero =>
      have e : A 0 = ⊥ := by simp [A]
      rw [e, finrank_bot]
      exact Nat.zero_le _
    | succ k ih =>
      have prev := ih (by omega)
      let i : Fin m := ⟨k, hk⟩
      let C := B k ⊔ Submodule.span ℚ {w i}
      have incl : B k ≤ C := le_sup_left
      have wi : w i ∈ C := (show Submodule.span ℚ {w i} ≤ C from le_sup_right)
        (Submodule.mem_span_singleton_self _)
      have next (x : V) (h : s i = x ∨ w i = x) : x ∈ B (k+1) :=
        Submodule.subset_span (show x ∈ {y : V | ∃ j : Fin m, j.val < k+1 ∧ (s j = y ∨ w j = y)}
          from ⟨i, Nat.lt_succ_self k, h⟩)
      have insideNext : C ≤ B (k+1) := by
        refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro x ⟨j,hj,hx⟩
          apply Submodule.subset_span
          exact ⟨j, by omega, hx⟩
        · rintro x (hx : x ∈ ({w i} : Set V))
          rw [Set.mem_singleton_iff.mp hx]
          exact next _ (Or.inr rfl)
      have vanishes : C ≤ LinearMap.ker (f i) := by
        refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨j,hj,hx⟩
          change f i _ = 0
          rcases hx with rfl | rfl
          · exact (triangular i).2 j hj
          · exact silent j i (Nat.le_of_lt hj)
        · rintro x (hx : x ∈ ({w i} : Set V))
          rw [Set.mem_singleton_iff.mp hx]
          exact silent i i le_rfl
      have step : Module.finrank ℚ C < Module.finrank ℚ (B (k+1)) := by
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne insideNext ?_
        intro e
        have h : s i ∈ C := e.symm ▸ next _ (Or.inl rfl)
        exact (triangular i).1 (vanishes h)
      have extend (P : Submodule ℚ E) (old : A k ≤ P) (now : u i ∈ P) :
          A (k+1) ≤ P := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        by_cases h : j.val < k
        · exact old (first j h)
        · have e : j = i := Fin.ext (by change j.val = k; omega)
          subst j
          exact now
      by_cases h : u i ∈ A k
      · have d := Submodule.finrank_mono (extend (A k) le_rfl h)
        have e := Submodule.finrank_mono incl
        omega
      · have more : Module.finrank ℚ (B k) < Module.finrank ℚ C := by
          apply Submodule.finrank_lt_finrank_of_lt
          exact lt_of_le_of_ne incl (fun eq => fresh i h (eq.symm ▸ wi))
        let L := Submodule.span ℚ {u i}
        have bound : A (k+1) ≤ A k ⊔ L :=
          extend _ le_sup_left ((show L ≤ A k ⊔ L from le_sup_right)
            (Submodule.mem_span_singleton_self _))
        have hu : u i ≠ 0 := by
          intro e
          exact h (e.symm ▸ (A k).zero_mem)
        have one : Module.finrank ℚ L = 1 := finrank_span_singleton hu
        have add := Submodule.finrank_sup_add_finrank_inf_eq (A k) L
        have d := Submodule.finrank_mono bound
        omega

  -- Pack a triple of vectors as the columns or rows of a 3 by 3 matrix.
  let D := A m
  let flat : (I → D) →ₗ[ℚ] V :=
    { toFun := fun a k => if b then (a (idx.symm k).1).val (idx.symm k).2
                          else (a (idx.symm k).2).val (idx.symm k).1
      map_add' := by intro a d; funext k; cases b <;> rfl
      map_smul' := by intro t a; funext k; cases b <;> rfl }
  have column (i : Fin m) (v : E) : prodV b (u i) v ∈ LinearMap.range flat := by
    have hu : u i ∈ D := first i i.isLt
    refine ⟨fun j => v j • (⟨u i, hu⟩ : D), ?_⟩
    funext k
    cases b
    · exact mul_comm (v (idx.symm k).2) (u i (idx.symm k).1)
    · rfl
  have within (P : Submodule ℚ V) (hp : ∀ i, s i ∈ P ∧ w i ∈ P) :
      B m ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,hx⟩
    rcases hx with rfl | rfl
    · exact (hp i).1
    · exact (hp i).2
  have image : B m ≤ LinearMap.range flat := by
    apply within
    intro i
    obtain ⟨v,z,hv,hz,_⟩ := align i
    rw [hv,hz]
    exact ⟨column i v, column i z⟩
  have upper : Module.finrank ℚ (B m) ≤ 3 * Module.finrank ℚ (A m) := by
    calc
      _ ≤ Module.finrank ℚ (LinearMap.range flat) := Submodule.finrank_mono image
      _ ≤ Module.finrank ℚ (I → D) := LinearMap.finrank_range_le flat
      _ = 3 * Module.finrank ℚ (A m) := by
        rw [Module.finrank_pi_fintype ℚ (M := fun _ : I => D)]
        simp [I, D]
  have ambient := Submodule.finrank_mono (within H inside)
  have lower := grow m le_rfl
  change 3 * m ≤ 2 * Module.finrank ℚ H
  omega
