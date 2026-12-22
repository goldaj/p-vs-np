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

/-- Tight integral equalities for a nonsingular totally unimodular basis
force every coordinate of the rational solution to be integral. -/
theorem integralBasis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hu : M.IsTotallyUnimodular) (hn : M.det ≠ 0)
    (b : Fin n → ℤ) (x : Fin n → ℚ)
    (hx : ∀ i, ∑ j, (M i j : ℚ) * x j = (b i : ℚ)) :
    ∃ z : Fin n → ℤ, ∀ j, x j = (z j : ℚ) := by
  have sm : M.det ∈ Set.range SignType.cast := hu n id id Function.injective_id Function.injective_id
  have unit : M.det = 1 ∨ M.det = -1 := by
    obtain ⟨s, hs⟩ := sm
    cases s <;> simp at hs <;> omega
  let z := fun i => ∑ j, M.adjugate i j * b j
  have eq (i) : (z i : ℚ) = (M.det : ℚ) * x i := by
    calc
      _ = ∑ j, (M.adjugate i j : ℚ) * (∑ k, (M j k : ℚ) * x k) := by
        simp only [hx, z, Int.cast_sum, Int.cast_mul]
      _ = ∑ k, (((M.adjugate * M) i k : ℤ) : ℚ) * x k := by
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [adjugate_mul]
        simp [Matrix.one_apply, mul_ite, ite_mul]
  rcases unit with h | h
  · exact ⟨z, fun j => by simpa [h] using (eq j).symm⟩
  · refine ⟨fun j => -z j, fun j => ?_⟩
    rw [Int.cast_neg, eq, h]
    simp

/-- The active-basis form of Hoffman-Kruskal. A feasible point with
a full nonsingular set of tight constraints is integral. -/
theorem tightPoint {n : ℕ} {A : Matrix I (Fin n) ℤ} (ha : A.IsTotallyUnimodular)
    (b : I → ℤ) (x : Fin n → ℚ)
    (active : Fin n → I)
    (tight : ∀ i, ∑ j, (A (active i) j : ℚ) * x j = (b (active i) : ℚ))
    (basis : (A.submatrix active id).det ≠ 0) :
    ∃ z : Fin n → ℤ, ∀ j, x j = (z j : ℚ) :=
  integralBasis _ (ha.submatrix active id) basis (b ∘ active) x tight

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

/-- Rank-one triangular join (the 2-sum sign convention with an upper block). -/
theorem twoSum {A : Matrix I J ℤ} {B : Matrix K L ℤ} (a : I → ℤ) (b : L → ℤ)
    (left : RowSigning (Matrix.of fun i => Sum.elim (A i) (fun _ : Unit => a i)))
    (right : RowSigning (extra B b)) :
    (joined A (Matrix.of fun i l => a i * b l) B).IsTotallyUnimodular := by
  apply RowSigning.tu
  apply glue
  intro S
  obtain ⟨d, hd, ht⟩ := left S
  refine ⟨d, hd, fun j => ht (.inl j), ?_⟩
  let p := ∑ i ∈ S, d i * a i
  have hp : Tiny p := ht (.inr ())
  have profile : (fun l => ∑ i ∈ S, d i * (a i * b l)) = fun l => p * b l := by
    funext l
    simp only [p, Finset.sum_mul, mul_assoc]
  change Balances B (fun l => ∑ i ∈ S, d i * (a i * b l))
  rw [profile]
  obtain ⟨zero, plus, minus⟩ := extraBalances right
  rcases hp with hp | hp | hp
  · simp only [hp, zero_mul]
    exact zero
  · simpa only [hp, one_mul] using plus
  · simp only [hp, neg_one_mul]
    exact minus

/-- All feasible pairs for the three tiny coordinates p, q and p+q. -/
lemma seven {p q : ℤ} (hp : Tiny p) (hq : Tiny q) (hs : Tiny (p+q)) :
    (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 0) ∨
    (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = -1) ∨
    (p = 1 ∧ q = -1) ∨ (p = -1 ∧ q = 1) := by
  unfold Tiny at *
  omega

/-- A rank-two triangular join with explicit signing hypotheses.
The left interface columns are a, c, a+c. On the right each of the
three rows b, e, b-e only needs to admit an extension separately. -/
theorem threeSum {A : Matrix I J ℤ} {B : Matrix K L ℤ}
    (a c : I → ℤ) (b e : L → ℤ)
    (left : RowSigning (Matrix.of fun i => Sum.elim (A i)
      (fun z : Fin 3 => if z = 0 then a i else if z = 1 then c i else a i + c i)))
    (hb : RowSigning (extra B b)) (he : RowSigning (extra B e))
    (hbe : RowSigning (extra B (b - e))) :
    (joined A (Matrix.of fun i l => a i * b l + c i * e l) B).IsTotallyUnimodular := by
  apply RowSigning.tu
  apply glue
  intro S
  obtain ⟨d, hd, ht⟩ := left S
  refine ⟨d, hd, fun j => ht (.inl j), ?_⟩
  let p := ∑ i ∈ S, d i * a i
  let q := ∑ i ∈ S, d i * c i
  have hp : Tiny p := ht (.inr 0)
  have hq : Tiny q := ht (.inr 1)
  have hs : Tiny (p+q) := by
    have h : Tiny (∑ i ∈ S, d i * (a i + c i)) := ht (.inr 2)
    simpa only [p, q, mul_add, Finset.sum_add_distrib] using h
  have profile : (fun l => ∑ i ∈ S, d i * (a i * b l + c i * e l)) =
      fun l => p * b l + q * e l := by
    funext l
    simp only [p, q, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  change Balances B (fun l => ∑ i ∈ S, d i * (a i * b l + c i * e l))
  rw [profile]
  obtain ⟨zero, bp, bn⟩ := extraBalances hb
  obtain ⟨_, ep, en⟩ := extraBalances he
  obtain ⟨_, dp, dn⟩ := extraBalances hbe
  rcases seven hp hq hs with
    ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · simp only [h, k, zero_mul, add_zero]
    exact zero
  · simpa [h, k] using bp
  · simp only [h, k, zero_mul, neg_one_mul, add_zero]
    exact bn
  · simpa [h, k] using ep
  · simp only [h, k, zero_mul, neg_one_mul, zero_add]
    exact en
  · simp only [h, k, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact dp
  · have eq : (fun l => p * b l + q * e l) = -(b - e) := by
      funext l
      simp [h, k, sub_eq_add_neg, add_comm]
    rw [eq]
    exact dn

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

/- Integrality of all rational extreme points, with the tight basis derived
from the midpoint condition instead of supplied as a hypothesis. -/
namespace SignedBases.Polyhedron

variable {I : Type*} {n : ℕ}

def Feasible (A : Matrix I (Fin n) ℤ) (b : I → ℤ) (x : Fin n → ℚ) : Prop :=
  ∀ i, ∑ j, (A i j : ℚ) * x j ≤ (b i : ℚ)

def Extreme (A : Matrix I (Fin n) ℤ) (b : I → ℤ) (x : Fin n → ℚ) : Prop :=
  Feasible A b x ∧ ∀ y z, Feasible A b y → Feasible A b z →
    (∀ i, y i + z i = x i + x i) → y = x

/-- Finitely many affine inequalities allow a common two-sided step
if the slope of each tight one is zero. -/
lemma radius (a b v : I → ℚ) (ok : ∀ i, a i ≤ b i)
    (flat : ∀ i, a i = b i → v i = 0) (S : Finset I) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, |t| ≤ r → ∀ i ∈ S, a i + t * v i ≤ b i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨r, hr, old⟩ := ih
    obtain ⟨s, hs, step⟩ : ∃ s : ℚ, 0 < s ∧ ∀ t : ℚ, |t| ≤ s → a i + t * v i ≤ b i := by
      by_cases h : v i = 0
      · exact ⟨1, zero_lt_one, fun t _ => by simpa [h] using ok i⟩
      have strict : a i < b i := lt_of_le_of_ne (ok i) (fun eq => h (flat i eq))
      have pos := abs_pos.mpr h
      refine ⟨(b i - a i) / |v i|, div_pos (sub_pos.mpr strict) pos, fun t ht => ?_⟩
      have hb : t * v i ≤ b i - a i := calc
        _ ≤ |t * v i| := le_abs_self _
        _ = |t| * |v i| := abs_mul _ _
        _ ≤ _ := (le_div_iff₀ pos).mp ht
      exact (add_le_of_le_sub_left hb)
    refine ⟨min r s, lt_min hr hs, fun t ht j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact step t (ht.trans (min_le_right _ _))
    · exact old t (ht.trans (min_le_left _ _)) j hj

lemma rigid [Fintype I] {A : Matrix I (Fin n) ℤ} {b : I → ℤ} {x : Fin n → ℚ}
    (hx : Extreme A b x) (w : Fin n → ℤ)
    (flat : ∀ i, (∑ j, (A i j : ℚ) * x j) = (b i : ℚ) →
      (∑ j, w j * A i j) = 0) : ∀ i, w i = 0 := by
  let a := fun i => ∑ j, (A i j : ℚ) * x j
  let v := fun i => ∑ j, w j * A i j
  obtain ⟨r, hr, step⟩ := radius a (fun i => (b i : ℚ)) (fun i => (v i : ℚ)) hx.1
    (fun i h => by rw [show v i = 0 from flat i h, Int.cast_zero])
    Finset.univ
  let y := fun (t : ℚ) i => x i + t * (w i : ℚ)
  have both (t : ℚ) (ht : |t| ≤ r) : Feasible A b (y t) := by
    intro i
    refine le_trans (le_of_eq ?_) (step t ht i (Finset.mem_univ _))
    simp only [y, a, v, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have eq := hx.2 (y r) (y (-r)) (both r (by rw [abs_of_pos hr]))
    (both (-r) (by rw [abs_neg, abs_of_pos hr])) (by intro i; unfold y; ring)
  intro i
  have hi : x i + r * (w i : ℚ) = x i := congrFun eq i
  have hzero : (w i : ℚ) = 0 := (mul_eq_zero.mp (add_eq_left.mp hi)).resolve_left hr.ne'
  exact Int.cast_eq_zero.mp hzero

/-- A rational extreme point has a nonsingular tight basis. -/
theorem activeBasis [Fintype I] {A : Matrix I (Fin n) ℤ} {b : I → ℤ} {x : Fin n → ℚ}
    (hx : Extreme A b x) :
    ∃ a : Fin n → I, (A.submatrix a id).det ≠ 0 ∧
      ∀ i, ∑ j, (A (a i) j : ℚ) * x j = (b (a i) : ℚ) := by
  classical
  let C := Aᵀ.fromCols (1 : Matrix (Fin n) (Fin n) ℤ)
  let hit : I ⊕ Fin n → Prop :=
    Sum.elim (fun i => (∑ j, (A i j : ℚ) * x j) = (b i : ℚ)) (fun _ => False)
  let P := fun S : Finset (Fin n) =>
    ∃ f : Fin n → I ⊕ Fin n, (C.submatrix id f).det ≠ 0 ∧ ∀ i ∈ S, hit (f i)
  have init : P ∅ := by
    refine ⟨Sum.inr, ?_, by simp⟩
    change (1 : Matrix (Fin n) (Fin n) ℤ).det ≠ 0
    rw [Matrix.det_one]
    decide
  obtain ⟨S, ⟨f, hf, ok⟩, best⟩ := Pivot.maximalSet P init
  have tight (p : Fin n) : hit (f p) := by
    by_cases hp : p ∈ S
    · exact ok p hp
    exfalso
    let w := (C.submatrix id f).adjugate p
    have flat (i) (hi : (∑ j, (A i j : ℚ) * x j) = (b i : ℚ)) :
        ∑ j, w j * A i j = 0 := by
      by_contra h
      apply best p hp
      refine ⟨Function.update f p (Sum.inl i), ?_, ?_⟩
      · rw [← Pivot.pivotDet]
        exact h
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hs
        · rw [Function.update_self]
          exact hi
        · have ne : j ≠ p := fun eq => hp (eq ▸ hs)
          simpa [ne] using ok j hs
    have hw := rigid hx w flat
    apply hf
    have z : ((C.submatrix id f).adjugate * C.submatrix id f) p p = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [show (C.submatrix id f).adjugate p j = 0 from hw j, zero_mul]
    simpa [adjugate_mul] using z
  have pick (i) : ∃ j, f i = Sum.inl j := by
    have h := tight i
    cases he : f i with
    | inl j => exact ⟨j, rfl⟩
    | inr j => rw [he] at h; exact False.elim h
  choose a he using pick
  refine ⟨a, ?_, ?_⟩
  · have eq : C.submatrix id f = (A.submatrix a id)ᵀ := by
      ext i j
      rw [Matrix.submatrix_apply, he]
      rfl
    rwa [eq, det_transpose] at hf
  · intro i
    have h := tight i
    rw [he] at h
    exact h

/-- Hoffman-Kruskal integrality, with every finite inequality included.
The polyhedron may be unbounded and need not be full dimensional. -/
theorem hoffmanKruskal [Fintype I] {A : Matrix I (Fin n) ℤ} (ha : A.IsTotallyUnimodular)
    (b : I → ℤ) (x : Fin n → ℚ) (hx : Extreme A b x) :
    ∃ z : Fin n → ℤ, ∀ j, x j = (z j : ℚ) := by
  obtain ⟨a, hn, ht⟩ := activeBasis hx
  exact tightPoint ha b x a ht hn

end SignedBases.Polyhedron

/- Convert the signing hypotheses on the two interfaces to standard TU
hypotheses. These directions do not assume any choice of a representation. -/
namespace SignedBases

variable {I J K L : Type*}

theorem tuTwoSum {A : Matrix I J ℤ} {B : Matrix K L ℤ} (a : I → ℤ) (b : L → ℤ)
    (left : (Matrix.of fun i => Sum.elim (A i) (fun _ : Unit => a i)).IsTotallyUnimodular)
    (right : (extra B b).IsTotallyUnimodular) :
    (joined A (Matrix.of fun i l => a i * b l) B).IsTotallyUnimodular :=
  twoSum a b ((signing_iff _).mpr left) ((signing_iff _).mpr right)

theorem tuThreeSum {A : Matrix I J ℤ} {B : Matrix K L ℤ}
    (a c : I → ℤ) (b e : L → ℤ)
    (left : (Matrix.of fun i => Sum.elim (A i)
      (fun z : Fin 3 => if z = 0 then a i else if z = 1 then c i else a i + c i)).IsTotallyUnimodular)
    (hb : (extra B b).IsTotallyUnimodular) (he : (extra B e).IsTotallyUnimodular)
    (hbe : (extra B (b - e)).IsTotallyUnimodular) :
    (joined A (Matrix.of fun i l => a i * b l + c i * e l) B).IsTotallyUnimodular :=
  threeSum a c b e ((signing_iff _).mpr left) ((signing_iff _).mpr hb)
    ((signing_iff _).mpr he) ((signing_iff _).mpr hbe)

end SignedBases

/- A row signing of the Seymour core, using just 32 masks. -/
namespace SignedBases.Seymour

def core : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j =>
  if i = j then 1 else if (i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val then -1 else 0

def mask (u : Fin 5 → Bool) : ℕ :=
  (u 0).toNat + 2*(u 1).toNat + 4*(u 2).toNat + 8*(u 3).toNat + 16*(u 4).toNat

/-- Set bits select the positive rows within the support. -/
def sign (u : Fin 5 → Bool) (i : Fin 5) : ℤ :=
  let table : List ℕ := [0,0,0,0,0,1,0,0,0,1,2,3,0,1,0,3,0,0,2,0,4,4,6,6,0,0,2,3,0,12,6,0]
  if (table.getD (mask u) 0).testBit i.val then 1 else -1

def bits (a b c d e : Bool) (i : Fin 5) :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

local instance (z : ℤ) : Decidable (Tiny z) := by unfold Tiny; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem table_correct : ∀ a b c d e : Bool, ∀ j : Fin 5,
    let u := bits a b c d e
    Tiny (∑ i, if u i then sign u i * core i j else 0) := by
  decide

theorem signs : RowSigning core := by
  intro S
  let u := fun i => decide (i ∈ S)
  have ext : bits (u 0) (u 1) (u 2) (u 3) (u 4) = u := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  refine ⟨sign u, ?_, ?_⟩
  · intro i _
    unfold sign
    dsimp only
    split <;> simp
  · intro j
    have hh := table_correct (u 0) (u 1) (u 2) (u 3) (u 4) j
    rw [ext] at hh
    simpa [u, ← Finset.sum_filter] using hh

theorem r10 : ((1 : Matrix (Fin 5) (Fin 5) ℤ).fromCols core).IsTotallyUnimodular :=
  (Matrix.one_fromCols_isTotallyUnimodular_iff core).mpr signs.tu

end SignedBases.Seymour
