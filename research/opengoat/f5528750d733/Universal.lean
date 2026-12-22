import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic

/-
Row signing and integral bases over the integers.
The determinant argument uses only the cofactor identity and parity.
-/

open Matrix

namespace SignedBases

def Tiny (x : ℤ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

lemma Tiny.mul {a b : ℤ} (ha : Tiny a) (hb : Tiny b) : Tiny (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> unfold Tiny <;> decide

lemma Tiny.negPow (n : ℕ) : Tiny ((-1 : ℤ) ^ n) := by
  induction n with
  | zero => exact Or.inr (Or.inl (pow_zero _))
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (Or.inr (Or.inr rfl))

lemma Tiny.sign {x : ℤ} (h : Tiny x) : x ∈ Set.range SignType.cast := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

variable {I J : Type*}

/-- Every finite set of rows admits signs with column sums in {-1, 0, 1}. -/
def RowSigning (A : Matrix I J ℤ) : Prop :=
  ∀ S : Finset I, ∃ d : I → ℤ, (∀ i ∈ S, d i = 1 ∨ d i = -1) ∧
    ∀ j, Tiny (∑ i ∈ S, d i * A i j)

/-- Sign the nonzero coordinates of c on a submatrix and extend by zero. -/
lemma supportSigning {A : Matrix I J ℤ} (ha : RowSigning A)
    {k : ℕ} (f : Fin k → I) (g : Fin k → J) (hf : Function.Injective f)
    (c : Fin k → ℤ) (hc : ∀ i, Tiny (c i)) :
    ∃ d : Fin k → ℤ, (∀ i, c i ≠ 0 → d i = 1 ∨ d i = -1) ∧
      (∀ i, (2 : ℤ) ∣ d i - c i) ∧
      ∀ j, Tiny (∑ i, d i * A (f i) (g j)) := by
  classical
  let T := Finset.univ.filter fun i => c i ≠ 0
  obtain ⟨s, hs, sums⟩ := ha (T.image f)
  let d := fun i => if c i ≠ 0 then s (f i) else 0
  have onT (i) (hi : c i ≠ 0) : d i = 1 ∨ d i = -1 := by
    have mem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    simpa only [d, ite_eq_left hi] using hs (f i) (Finset.mem_image_of_mem f mem)
  refine ⟨d, onT, ?_, ?_⟩
  · intro i
    by_cases h : c i = 0
    · simp [d, h]
    · have h₁ := onT i h
      have h₂ := hc i
      unfold Tiny at h₂
      omega
  · intro j
    have this := sums (g j)
    rw [Finset.sum_image hf.injOn] at this
    simpa only [d, T, Finset.sum_filter, ite_mul, zero_mul] using this

/-- If one row of the adjugate is tiny and its support has a balanced signing,
then the determinant is tiny. -/
lemma determinantStep {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℤ) (p : m)
    (hc : ∀ i, Tiny (M.adjugate p i))
    (d : m → ℤ) (hd : ∀ i, M.adjugate p i ≠ 0 → d i = 1 ∨ d i = -1)
    (parity : ∀ i, (2 : ℤ) ∣ d i - M.adjugate p i)
    (bal : ∀ j, Tiny (∑ i, d i * M i j)) : Tiny M.det := by
  by_cases zero : M.det = 0
  · exact Or.inl zero
  have adj (j) : (∑ i, M.adjugate p i * M i j) = if p = j then M.det else 0 := by
    change (M.adjugate * M) p j = _
    rw [adjugate_mul]
    simp [Matrix.one_apply, mul_ite]
  obtain ⟨i, hi⟩ : ∃ i, M.adjugate p i ≠ 0 := by
    by_contra! h
    have := adj p
    simp [h] at this
    exact zero this.symm
  let b := fun j => ∑ i, d i * M i j
  -- The signed column sum at each other column is even, hence zero.
  have off (j) (hj : p ≠ j) : b j = 0 := by
    have he : (2 : ℤ) ∣ b j - (∑ i, M.adjugate p i * M i j) := by
      unfold b
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro r _
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (parity r) _
    rw [adj j, ite_eq_right hj, sub_zero] at he
    have hb : Tiny (b j) := bal j
    unfold Tiny at hb
    omega
  -- Contract in the other order using M adj(M) = det(M) I.
  have heq : b p * M.adjugate p i = d i * M.det := by
    calc
      _ = ∑ j, b j * M.adjugate j i := by
        symm
        exact Finset.sum_eq_single p
          (fun j _ hj => by rw [off j hj.symm, zero_mul])
          (fun h => (h (Finset.mem_univ _)).elim)
      _ = ∑ r, d r * (M * M.adjugate) r i := by
        simp only [b, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [mul_adjugate]
        simp [Matrix.one_apply, mul_ite]
  have hb : Tiny (b p * M.adjugate p i) := (bal p).mul (hc i)
  rw [heq] at hb
  rcases hd i hi with hp | hp
  · rwa [hp, one_mul] at hb
  · rw [hp, neg_one_mul] at hb
    unfold Tiny at hb ⊢
    omega

/-- Ghouila-Houri, the sufficiency direction, with arbitrary index types. -/
theorem RowSigning.tu {A : Matrix I J ℤ} (ha : RowSigning A) :
    A.IsTotallyUnimodular := by
  suffices h : ∀ k (f : Fin k → I) (g : Fin k → J), Function.Injective f →
      Function.Injective g → Tiny (A.submatrix f g).det from
    fun k f g hf hg => (h k f g hf hg).sign
  intro k
  induction k with
  | zero =>
    intro f g _ _
    exact Or.inr (Or.inl Matrix.det_isEmpty)
  | succ k ih =>
    intro f g hf hg
    let M := A.submatrix f g
    let p : Fin (k+1) := 0
    have cof (i) : Tiny (M.adjugate p i) := by
      rw [adjugate_fin_succ_eq_det_submatrix]
      exact (Tiny.negPow _).mul (ih (f ∘ i.succAbove) (g ∘ p.succAbove)
        (hf.comp (Fin.succAbove_right_injective)) (hg.comp (Fin.succAbove_right_injective)))
    obtain ⟨d, hd, he, hb⟩ := supportSigning ha f g hf (M.adjugate p) cof
    exact determinantStep M p cof d hd he hb

/- Rectangular rank-one and rank-two joins. -/
variable {K L : Type*}

def joined (A : Matrix I J ℤ) (C : Matrix I L ℤ) (B : Matrix K L ℤ) :
    Matrix (I ⊕ K) (J ⊕ L) ℤ :=
  Matrix.of (Sum.elim (fun i => Sum.elim (A i) (C i))
    (fun k => Sum.elim (fun _ => 0) (B k)))

/-- The extra row has fixed positive sign. -/
def Balances (B : Matrix K L ℤ) (r : L → ℤ) : Prop :=
  ∀ T : Finset K, ∃ d : K → ℤ, (∀ k ∈ T, d k = 1 ∨ d k = -1) ∧
    ∀ l, Tiny (r l + ∑ k ∈ T, d k * B k l)

lemma Balances.neg {B : Matrix K L ℤ} {r : L → ℤ} (h : Balances B r) :
    Balances B (-r) := by
  intro T
  obtain ⟨d, hd, ht⟩ := h T
  refine ⟨fun i => -d i, fun i hi => ?_, fun l => ?_⟩
  · have := hd i hi
    change -d i = 1 ∨ -d i = -1
    omega
  · have := ht l
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    unfold Tiny at this ⊢
    omega

def extra (B : Matrix K L ℤ) (r : L → ℤ) : Matrix (K ⊕ Unit) L ℤ :=
  Matrix.of (Sum.elim (fun k => B k) (fun _ => r))

/-- The appended row may be absent, or present with either prescribed sign. -/
theorem extraBalances {B : Matrix K L ℤ} {r : L → ℤ} (h : RowSigning (extra B r)) :
    Balances B 0 ∧ Balances B r ∧ Balances B (-r) := by
  classical
  have pos : Balances B r := by
    intro T
    obtain ⟨d, hd, ht⟩ := h (T.disjSum {()})
    have sign := hd (Sum.inr ()) (by simp)
    have rest (i) (hi : i ∈ T) := hd (Sum.inl i) (by simpa using hi)
    rcases sign with hs | hs
    · refine ⟨fun i => d (.inl i), rest, fun l => ?_⟩
      have hh := ht l
      rw [Finset.sum_disjSum] at hh
      simpa [extra, hs, add_comm] using hh
    · refine ⟨fun i => -d (.inl i), fun i hi => ?_, fun l => ?_⟩
      · have := rest i hi
        change -d (.inl i) = 1 ∨ -d (.inl i) = -1
        omega
      · have hh := ht l
        rw [Finset.sum_disjSum] at hh
        simp [extra, hs] at hh
        simp only [neg_mul, Finset.sum_neg_distrib]
        unfold Tiny at hh ⊢
        omega
  refine ⟨?_, pos, pos.neg⟩
  intro T
  obtain ⟨d, hd, ht⟩ := h (T.disjSum ∅)
  refine ⟨fun i => d (.inl i), fun i hi => hd _ (by simpa using hi), fun l => ?_⟩
  have hh := ht l
  rw [Finset.sum_disjSum] at hh
  simpa [extra] using hh

/-- Glue two independent row signings by matching the interface profile. -/
theorem glue {A : Matrix I J ℤ} {C : Matrix I L ℤ} {B : Matrix K L ℤ}
    (h : ∀ S : Finset I, ∃ d : I → ℤ, (∀ i ∈ S, d i = 1 ∨ d i = -1) ∧
      (∀ j, Tiny (∑ i ∈ S, d i * A i j)) ∧
      Balances B (fun l => ∑ i ∈ S, d i * C i l)) :
    RowSigning (joined A C B) := by
  intro W
  obtain ⟨d, hd, left, ok⟩ := h W.toLeft
  obtain ⟨e, he, right⟩ := ok W.toRight
  refine ⟨Sum.elim d e, ?_, ?_⟩
  · rintro (i | k) hi
    · exact hd i (by simpa using hi)
    · exact he k (by simpa using hi)
  · intro j
    rw [← Finset.toLeft_disjSum_toRight (u := W), Finset.sum_disjSum]
    cases j with
    | inl j => simpa [joined] using left j
    | inr l => simpa [joined] using right l

end SignedBases

/- The converse. Grow the number of parity matches in a moving basis.
Neither the column set nor the ambient row set needs to be finite. -/
namespace SignedBases.Pivot

variable {n : ℕ} {J : Type*}

def val (A : Matrix (Fin n) J ℤ) (d : Fin n → ℤ) (j : J) : ℤ :=
  ∑ i, d i * A i j

def Match (A : Matrix (Fin n) J ℤ) (d : Fin n → ℤ) (j : J) : Prop :=
  (2 : ℤ) ∣ (∑ i, A i j) - val A d j

/-- Each column is balanced. A mismatch can occur only at a zero. -/
def Legal (A : Matrix (Fin n) J ℤ) (d : Fin n → ℤ) : Prop :=
  ∀ j, Tiny (val A d j) ∧ (val A d j ≠ 0 → Match A d j)

lemma extend {A : Matrix (Fin n) J ℤ} {d w : Fin n → ℤ}
    (hd : Legal A d) (hw : ∀ j, Tiny (val A w j))
    (keep : ∀ j, Match A d j → val A w j = 0) :
    Legal A (d + w) ∧ (∀ j, Match A d j → Match A (d+w) j) ∧
    ∀ j, val A w j ≠ 0 → Match A (d+w) j := by
  have add (j) : val A (d+w) j = val A d j + val A w j := by
    simp only [val, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have put (j) (h : Match A d j) : Match A (d+w) j := by
    unfold Match
    rw [add, keep j h, add_zero]
    exact h
  have new (j) (h : val A w j ≠ 0) : Match A (d+w) j := by
    have old : ¬ Match A d j := fun r => h (keep j r)
    have ht := hw j
    unfold Match at old ⊢
    rw [add]
    unfold Tiny at ht
    omega
  refine ⟨?_, put, new⟩
  intro j
  by_cases hj : Match A d j
  · exact ⟨by rw [add, keep j hj, add_zero]; exact (hd j).1, fun _ => put j hj⟩
  · have zero : val A d j = 0 := by
      by_contra h
      exact hj ((hd j).2 h)
    rw [add, zero, zero_add]
    exact ⟨hw j, new j⟩

/-- A signed determinant is exactly the change made by an adjugate row. -/
lemma pivotDet (A : Matrix (Fin n) J ℤ) (f : Fin n → J) (p : Fin n) (j : J) :
    val A ((A.submatrix id f).adjugate p) j =
      (A.submatrix id (Function.update f p j)).det := by
  let M := A.submatrix id f
  let col := fun i => A i j
  have eq : M.updateCol p col = A.submatrix id (Function.update f p j) := by
    ext i k
    by_cases h : k = p <;> simp [h, M, col, Function.update]
  rw [← eq, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

lemma tinyDet {A : Matrix (Fin n) J ℤ} (ha : A.IsTotallyUnimodular)
    (f : Fin n → J) : Tiny (A.submatrix id f).det := by
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff A).mp ha n id f
  rw [← hs]
  cases s <;> simp [Tiny]

lemma maximalSet (P : Finset (Fin n) → Prop) (h0 : P ∅) :
    ∃ S, P S ∧ ∀ p, p ∉ S → ¬ P (insert p S) := by
  classical
  let C := (Finset.univ : Finset (Fin n)).powerset.filter P
  have hc : C.Nonempty := ⟨∅, by simp [C, h0]⟩
  obtain ⟨S, hs, best⟩ := Finset.exists_max_image C Finset.card hc
  refine ⟨S, (Finset.mem_filter.mp hs).2, ?_⟩
  intro i hi h
  have mem : insert i S ∈ C := by simp [C, h]
  have := best _ mem
  rw [Finset.card_insert_of_notMem hi] at this
  omega

/-- Either exchange an unmatched column with a matched one, or move the
signing by an adjugate row that vanishes on all already matched columns. -/
theorem matchBasis (A : Matrix (Fin n) J ℤ) (ha : A.IsTotallyUnimodular)
    (g : Fin n → J) (hg : (A.submatrix id g).det ≠ 0) :
    ∃ d f, Legal A d ∧ (A.submatrix id f).det ≠ 0 ∧ ∀ i, Match A d (f i) := by
  let P := fun S : Finset (Fin n) =>
    ∃ d f, Legal A d ∧ (A.submatrix id f).det ≠ 0 ∧ ∀ i ∈ S, Match A d (f i)
  have init : P ∅ := by
    refine ⟨0, g, ?_, hg, by simp⟩
    intro j
    simp [Tiny, val]
  obtain ⟨S, ⟨d, f, hd, hf, ok⟩, best⟩ := maximalSet P init
  refine ⟨d, f, hd, hf, fun p => ?_⟩
  by_cases hp : p ∈ S
  · exact ok p hp
  exfalso
  let w := (A.submatrix id f).adjugate p
  have small (j) : Tiny (val A w j) := by
    unfold w
    rw [pivotDet]
    exact tinyDet ha _
  have keep (j) (hj : Match A d j) : val A w j = 0 := by
    by_contra h
    apply best p hp
    refine ⟨d, Function.update f p j, hd, ?_, ?_⟩
    · rw [← pivotDet]
      exact h
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hs
      · simpa using hj
      · have hne : i ≠ p := fun eq => hp (eq ▸ hs)
        simpa [hne] using ok i hs
  have nz : val A w (f p) ≠ 0 := by
    change ((A.submatrix id f).adjugate * (A.submatrix id f)) p p ≠ 0
    rw [Matrix.adjugate_mul]
    simpa using hf
  obtain ⟨hw, preserve, gain⟩ := extend hd small keep
  apply best p hp
  refine ⟨d+w, f, hw, hf, ?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hs
  · exact gain _ nz
  · exact preserve _ (ok i hs)

lemma parity {A : Matrix (Fin n) J ℤ} (ha : A.IsTotallyUnimodular)
    {d : Fin n → ℤ} {f : Fin n → J}
    (hn : (A.submatrix id f).det ≠ 0) (h : ∀ i, Match A d (f i)) (i : Fin n) :
    (2 : ℤ) ∣ 1 - d i := by
  let M := A.submatrix id f
  have he (j) : (2 : ℤ) ∣ ∑ k, (1 - d k) * M k j := by
    simpa only [M, Matrix.submatrix_apply, id_eq, sub_mul, one_mul, Finset.sum_sub_distrib,
      Match, val] using h j
  have eq : (∑ j, (∑ k, (1 - d k) * M k j) * M.adjugate j i) =
      (1 - d i) * M.det := by
    calc
      _ = ∑ r, (1 - d r) * (M * M.adjugate) r i := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [mul_adjugate]
        simp [Matrix.one_apply, mul_ite]
  have dvd : (2 : ℤ) ∣ (1 - d i) * M.det := by
    rw [← eq]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (he j) _
  have small : Tiny M.det := tinyDet ha f
  rcases small with z | u | u
  · exact (hn z).elim
  · simpa [u] using dvd
  · rw [u, mul_neg_one, dvd_neg] at dvd
    exact dvd

theorem allRows (A : Matrix (Fin n) J ℤ) (ha : A.IsTotallyUnimodular) :
    ∃ d : Fin n → ℤ, (∀ i, d i = 1 ∨ d i = -1) ∧ ∀ j, Tiny (val A d j) := by
  let C := A.fromCols (1 : Matrix (Fin n) (Fin n) ℤ)
  have hc : C.IsTotallyUnimodular := ha.fromCols_one
  have idcols : C.submatrix id Sum.inr = (1 : Matrix (Fin n) (Fin n) ℤ) := rfl
  obtain ⟨d, f, hd, hn, h⟩ := matchBasis C hc Sum.inr (by rw [idcols, Matrix.det_one]; decide)
  refine ⟨d, ?_, fun j => (hd (Sum.inl j)).1⟩
  intro i
  have hi := parity hc hn h i
  have tiny : Tiny (d i) := by
    have hh : Tiny (∑ j, d j * (1 : Matrix (Fin n) (Fin n) ℤ) j i) := (hd (Sum.inr i)).1
    simpa [Matrix.one_apply, mul_ite] using hh
  unfold Tiny at tiny
  omega

end SignedBases.Pivot

namespace SignedBases

variable {I J : Type*}

/-- Ghouila-Houri for the finite row sets of an integer matrix.
The two ambient index types are arbitrary. -/
theorem signing_iff (A : Matrix I J ℤ) : RowSigning A ↔ A.IsTotallyUnimodular := by
  classical
  refine ⟨RowSigning.tu, ?_⟩
  intro ha S
  let e := S.equivFin
  let f := fun i => (e.symm i).val
  obtain ⟨d, hd, hb⟩ := Pivot.allRows (A.submatrix f id) (ha.submatrix f id)
  let a := fun i => if hi : i ∈ S then d (e ⟨i, hi⟩) else 0
  refine ⟨a, fun i hi => ?_, fun j => ?_⟩
  · simpa [a, hi] using hd (e ⟨i, hi⟩)
  · have inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
    have image : Finset.univ.image f = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        exact (e.symm k).property
      · intro hi
        exact Finset.mem_image.mpr ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp [f]⟩
    have af (i) : a (f i) = d i := by
      simp [a, f, (e.symm i).property]
    have eq : (∑ i ∈ S, a i * A i j) = Pivot.val (A.submatrix f id) d j := by
      calc
        _ = ∑ i ∈ Finset.univ.image f, a i * A i j :=
          congrArg (fun T => ∑ i ∈ T, a i * A i j) image.symm
        _ = _ := by
          rw [Finset.sum_image inj.injOn]
          simp only [af, Pivot.val, Matrix.submatrix_apply, id_eq]
    rw [eq]
    exact hb j

end SignedBases

open SignedBases

theorem universalJoin (R H K L : Type) [Fintype R]
    (P : Matrix R H ℤ) (C : Matrix R L ℤ) (B : Matrix K L ℤ) :
    (∀ (I J : Type) (A : Matrix I J ℤ) (X : Matrix I R ℤ),
      (A.fromCols (X * P)).IsTotallyUnimodular →
      (Matrix.fromBlocks A (X * C) 0 B).IsTotallyUnimodular) ↔
    ∀ p : R → ℤ, (∀ h, |∑ i, p i * P i h| ≤ 1) →
      (B.fromRows (Matrix.of fun _ : Unit => fun l => ∑ i, p i * C i l)).IsTotallyUnimodular := by
  classical
  constructor
  · intro test p hp
    let X : Matrix Unit R ℤ := Matrix.of fun _ => p
    let A : Matrix Unit Empty ℤ := 0
    have left : RowSigning (A.fromCols (X * P)) := by
      intro S
      refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, ?_⟩
      rintro (j | h)
      · exact isEmptyElim j
      by_cases hs : () ∈ S
      · have eq : S = {()} := by ext u; cases u; simp [hs]
        rw [eq, Finset.sum_singleton, one_mul]
        change Tiny (∑ i, p i * P i h)
        have := abs_le.mp (hp h)
        unfold Tiny
        omega
      · have eq : S = ∅ := by ext u; cases u; simp [hs]
        rw [eq, Finset.sum_empty]
        exact Or.inl rfl
    have tu := test Unit Empty A X left.tu
    have h := tu.submatrix (Sum.swap : K ⊕ Unit → Unit ⊕ K) (Sum.inr : L → Empty ⊕ L)
    have eq : (Matrix.fromBlocks A (X * C) 0 B).submatrix Sum.swap Sum.inr =
        B.fromRows (Matrix.of fun _ : Unit => fun l => ∑ i, p i * C i l) := by
      ext k l
      cases k <;> rfl
    rwa [eq] at h
  · intro test I J A X left
    have eq : Matrix.fromBlocks A (X * C) 0 B = joined A (X * C) B := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [eq]
    apply RowSigning.tu
    apply glue
    intro S
    obtain ⟨d,hd,hs⟩ := (signing_iff _).mpr left S
    refine ⟨d, hd, fun j => hs (Sum.inl j), ?_⟩
    let p := fun i => ∑ r ∈ S, d r * X r i
    have contract {Y : Type} (D : Matrix R Y ℤ) (j : Y) :
        (∑ r ∈ S, d r * (X * D) r j) = ∑ i, p i * D i j := by
      simp only [p, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have hp (h : H) : |∑ i, p i * P i h| ≤ 1 := by
      have hh : Tiny (∑ r ∈ S, d r * (X * P) r h) := hs (Sum.inr h)
      rw [contract] at hh
      unfold Tiny at hh
      exact abs_le.mpr (by omega)
    have right := test p hp
    have he : B.fromRows (Matrix.of fun _ : Unit => fun l => ∑ i, p i * C i l) =
        extra B (fun l => ∑ r ∈ S, d r * (X * C) r l) := by
      ext i j
      cases i with
      | inl k => rfl
      | inr u => exact (contract C j).symm
    rw [he] at right
    exact (extraBalances ((signing_iff _).mpr right)).2.1
