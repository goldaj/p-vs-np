import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Sublists

theorem OG.Sd6ce8e259b943942ce636d2f713e1dc1 : let I := Fin 3
let L := Option I × Bool
let W := List L
let V := Fin 9 → ℚ
let F := V →ₗ[ℚ] ℚ
let R := Bool → L → V →ₗ[ℚ] V
let S := Bool → I → F
let phase := fun (w : W) ↦ decide (w.length % 2 = 1)
let go := fun (T : R) (b : Bool) (u : V) (w : W) ↦ w.foldl (fun z e ↦ (!z.1, T z.1 e z.2)) (b,u)
let st := fun (T : R) (x : V) (w : W) ↦ (go T false x w).2
let legal := fun (w : W) ↦ (w.filter fun a ↦ a.1.isNone).length ≤ 1 ∧ (w.length ≤ 3 ∨ (w.filter fun a ↦ !a.2).length ≤ 2)
let clean := fun (d : I) (w : W) ↦ ∀ e ∈ w, e.2 = true ∨ e.1 = some d
let passN := fun (T : R) (x : V) (C : S) (n : ℕ) ↦ ∀ w : W, legal w → w.length ≤ n → ∀ d, (C (phase w) d (st T x w) ≠ 0 ↔ clean d w)
let mark := fun (p : W) (a : L) (q : W) ↦ p ++ (a :: q)
let least := fun (T : R) (x : V) (f : F) (p : W) (a : L) (q : W) ↦
  let w := mark p a q
  legal w ∧ f (st T x w) ≠ 0 ∧ ∀ v : W, legal v → a ∈ v → phase v = phase w → v.length + 1 ≤ w.length → f (st T x v) = 0
let pad := fun (p : W) ↦ List.replicate (p.length % 2) ((some (0 : I),true) : L)
let seg := fun (p : W) (a : L) (q : W) (i : ℕ) ↦ mark p a (q.take (2*i))
let H := fun (C : S) (b : Bool) (a : L) ↦ ⨅ i : {i : I // a.1 ≠ some i}, LinearMap.ker (C b i.val)
let E := I → ℚ
let U := E →ₗ[ℚ] E
let J := V →ₗ[ℚ] V
let idx : (I × I) ≃ Fin 9 := finProdFinEquiv
let outer := fun (x y : E) (i : Fin 9) ↦ x (idx.symm i).1 * y (idx.symm i).2
let prodV := fun (b : Bool) (x y : E) ↦ if b then outer y x else outer x y
let tens := fun (b : Bool) (K : J) (A B : U) ↦ ∀ x y : E, K (prodV b x y) = prodV b (A x) (B y)
let r := fun A : U ↦ Module.finrank ℚ (LinearMap.range A)
let r9 := fun K : J ↦ Module.finrank ℚ (LinearMap.range K)
let dim := fun H : Submodule ℚ V ↦ Module.finrank ℚ H
let tri := fun (m : ℕ) (s : Fin m → V) (f : Fin m → F) ↦ ∀ j, f j (s j) ≠ 0 ∧ ∀ i : Fin m, i.val + 1 ≤ j.val → f j (s i) = 0
let nullAt := fun (H : Submodule ℚ V) (m : ℕ) (f : Fin m → F) ↦ H ⊓ ⨅ i, LinearMap.ker (f i)
let pairSys := fun (T : R) (x : V) ↦ (∃ u v, x = outer u v) ∧ ∀ b e, ∃ A B, tens false (T b e) A B
let cnt := fun (p : W) ↦ if p.length ≤ 1 then (8 : ℕ) else if p.length ≤ 13 then 7 else if p.length ≤ 15 then 6 else 5
let pre := fun (p : W) (i : ℕ) ↦ p.take (p.length % 2 + 2*i)
let key := fun (d : I) ↦ ((some d,false) : L)
let longRun := fun (T : R) (x : V) (C : S) (f : F) (p : W) (d : I) (q : W) ↦ pairSys T x ∧ passN T x C 26 ∧ least T x f p (key d) q ∧ 26 ≤ (mark p (key d) q).length
let obs := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : ℕ) ↦ st T x (seg p (key d) q i)
let echo := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : ℕ) ↦ st T x (seg (pad p) (key d) q i)
let house := fun (C : S) (p : W) (d : I) ↦ H C (phase (p ++ [key d])) (key d)
let tailTest := fun (T : R) (x : V) (f : F) (p : W) (d : I) (q : W) (g : Fin (cnt p) → F) ↦ ∀ (i : Fin (cnt p)) (u : W), phase u = phase (p ++ [key d]) → g i (st T x u) = f (st T x (u ++ q.drop (2*i.val)))
let gateMap := fun (T : R) (p : W) (d : I) ↦ T (phase p) (key d)
let samples := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : Fin (cnt p)) ↦ obs T x p d q i.val
let copies := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : Fin (cnt p)) ↦ echo T x p d q i.val;

∀ (T : R) (x : V) (C : S) (f : F) (p : W) (d : I) (q : W), longRun T x C f p d q → ∀ g : Fin (cnt p) → F, tailTest T x f p d q g → ∀ i j : Fin (cnt p), i.val + 1 ≤ j.val → g j (samples T x p d q i) = 0 := by
  intro I L W V F R S phase go st legal clean passN mark least pad seg H E U J
    idx outer prodV tens r r9 dim tri nullAt pairSys cnt pre key longRun obs echo
    house tailTest gateMap samples copies
    T x C f p d q hrun g htail i j hij
  have hleast := hrun.2.2.1
  -- Deleting a middle interval preserves the two filter bounds for legality.
  have splice (w : W) (a b : ℕ) (hab : a ≤ b) :
      (w.take a ++ w.drop b).Sublist w := by
    have h := (List.take_sublist_take_left (l := w) hab).append_right (w.drop b)
    rw [List.take_append_drop] at h
    exact h
  have shorten (w : W) (gap : ℕ) (hg : 0 < gap)
      (hs : w.Sublist (mark p (key d) q)) (hm : key d ∈ w)
      (hl : w.length + 2 * gap = (mark p (key d) q).length) :
      f (st T x w) = 0 := by
    refine hleast.2.2 w ?_ hm ?_ (by omega)
    · have h := hleast.1
      refine ⟨(hs.filter (fun a => a.1.isNone)).length_le.trans h.1, ?_⟩
      exact h.2.imp (fun hh => hs.length_le.trans hh)
        (fun hh => (hs.filter (fun a => !a.2)).length_le.trans hh)
    · have hp : w.length % 2 = (mark p (key d) q).length % 2 := by omega
      dsimp only [phase]
      rw [hp]
  -- A suffix at a fixed phase defines a linear score on the incoming state.
  have score (w : W) (b : Bool) : ∃ l : F, ∀ z : V, l z = f (go T b z w).2 := by
    induction w generalizing b with
    | nil => exact ⟨f, fun _ => rfl⟩
    | cons a w ih =>
      obtain ⟨l, hl⟩ := ih (!b)
      exact ⟨l.comp (T b a), fun z => hl (T b a z)⟩
  have bit (w : W) (b : Bool) (z : V) :
      (go T b z w).1 = if w.length % 2 = 0 then b else !b := by
    induction w generalizing b z with
    | nil => rfl
    | cons a w ih =>
      change (go T (!b) (T b a z) w).1 = _
      rw [ih, List.length_cons]
      by_cases he : w.length % 2 = 0
      · rw [ite_eq_left he, ite_eq_right (show (w.length + 1) % 2 ≠ 0 by omega)]
      · rw [ite_eq_right he, ite_eq_left (show (w.length + 1) % 2 = 0 by omega), Bool.not_not]
  have append_even (u w : W) (he : u.length % 2 = 0) :
      st T x (u ++ w) = (go T false (st T x u) w).2 := by
    have hu : go T false x u = (false, st T x u) :=
      Prod.ext (by rw [bit, ite_eq_left he]) rfl
    change (go T false x (u ++ w)).2 = _
    dsimp only [go] at hu ⊢
    rw [List.foldl_append, hu]
  -- A prefix of length at least 18 would give ten independent vectors in ℚ⁹.
  have cap : p.length ≤ 17 := by
    by_contra hlong
    have fits (k : Fin 10) : 2 * k.val ≤ p.length := by omega
    let v : Fin 10 → V := fun k => st T x (p.take (2 * k.val))
    have independent : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum t
      by_contra ht
      -- Test a relation at its last nonzero coefficient.
      let s := Finset.univ.filter (fun k => c k ≠ 0)
      have mem (k : Fin 10) : k ∈ s ↔ c k ≠ 0 := by simp [s]
      have hne : s.Nonempty := ⟨t, (mem t).mpr ht⟩
      let k := s.max' hne
      have hk : c k ≠ 0 := (mem k).mp (s.max'_mem hne)
      let w := p.drop (2 * k.val) ++ (key d :: q)
      obtain ⟨l, hl⟩ := score w false
      have evalAt (a : Fin 10) :
          l (v a) = f (st T x (p.take (2 * a.val) ++ w)) := by
        have even : (p.take (2 * a.val)).length % 2 = 0 := by
          rw [List.length_take, min_eq_left (fits a)]
          omega
        rw [append_even _ _ even]
        exact hl _
      have diag : l (v k) ≠ 0 := by
        rw [evalAt]
        dsimp only [w]
        rw [← List.append_assoc, List.take_append_drop]
        exact hleast.2.1
      have earlier (a : Fin 10) (ha : a < k) : l (v a) = 0 := by
        rw [evalAt]
        refine shorten _ (k.val - a.val) (by omega) ?_ ?_ ?_
        · rw [show w = p.drop (2 * k.val) ++ (key d :: q) from rfl, ← List.append_assoc]
          exact (splice p _ _ (by omega)).append_right (key d :: q)
        · simp [w, W]
        · simp only [w, mark, W, List.length_append, List.length_take, List.length_drop,
            List.length_cons]
          omega
      have heq : ∑ a, c a • l (v a) = 0 := by
        simpa only [map_sum, map_smul, map_zero] using congrArg (fun y : V => l y) hsum
      rw [Finset.sum_eq_single k] at heq
      · exact (mul_ne_zero hk diag) heq
      · intro a _ hneak
        by_cases ha : c a = 0
        · rw [ha, zero_smul]
        have hak : a ≤ k := Finset.le_max' s a ((mem a).mpr ha)
        rw [earlier a (lt_of_le_of_ne hak hneak), smul_zero]
      · simp
    have hsize := independent.fintype_card_le_finrank
    change Fintype.card (Fin 10) ≤ Module.finrank ℚ (Fin 9 → ℚ) at hsize
    simp at hsize
  -- The piecewise sample count now guarantees every requested suffix cut fits.
  have total := hrun.2.2.2
  simp only [mark, W, List.length_append, List.length_cons] at total
  have window : 2 * j.val ≤ q.length := by
    have hj := j.isLt
    dsimp only [cnt] at hj
    split at hj
    · omega
    split at hj
    · omega
    split at hj <;> omega
  let u := seg p (key d) q i.val
  have len : u.length = p.length + (2 * i.val + 1) := by
    simp only [u, seg, mark, W, List.length_append, List.length_cons, List.length_take]
    omega
  have same : phase u = phase (p ++ [key d]) := by
    have hp : u.length % 2 = (p ++ [key d]).length % 2 := by
      simp only [W, List.length_append, List.length_cons, List.length_nil]
      omega
    dsimp only [phase]
    rw [hp]
  change g j (st T x u) = 0
  rw [htail j u same]
  -- The marked letter stays in the word. Exactly 2(j-i) suffix letters go.
  refine shorten _ (j.val - i.val) (by omega) ?_ ?_ ?_
  · simpa only [u, seg, mark, W, List.append_assoc, List.cons_append] using
      ((splice q (2 * i.val) (2 * j.val) (by omega)).cons_cons (key d)).append_left p
  · simp [u, seg, mark, W]
  · simp only [mark, W, List.length_append, List.length_cons, List.length_drop]
    omega
