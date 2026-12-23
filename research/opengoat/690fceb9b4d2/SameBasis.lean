import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
The linear step in S03b, OpenGoat 690fceb9b4d2, Note 112 section 3.

A full-rank rectangularly selected minor of a symmetric matrix supplies
a full-rank *principal* minor with exactly the same chosen rows. We give
the pullback of the entire ambient form, so this also transports every
colour vector in a rectangular recognition identity.
-/

open Matrix

namespace SameBasis

variable {K X I Q : Type*} [Field K] [Fintype X] [Fintype I]

/-- Row and column selections need not agree. For cube applications they
vary the bits of a nonsingular minor of the pivot's cross block. -/
theorem principal_restriction (M : Matrix X X K) (sym : Mᵀ = M)
    (i j : I → X) (h : (M.submatrix j i).rank = Fintype.card I)
    (r : M.rank ≤ Fintype.card I) :
    (M.submatrix i i).rank = Fintype.card I ∧
    ∃ C : Matrix I X K, M = Cᵀ * M.submatrix i i * C := by
  let R := M.submatrix id i
  have hr : Fintype.card I ≤ R.rank := by
    rw [← h]
    exact rank_submatrix_le R j id
  have span : Submodule.span K (Set.range R.col) =
      Submodule.span K (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨a,rfl⟩
      exact ⟨i a,rfl⟩
    · rw [← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols]
      exact r.trans hr
  have gen : ∀ a : X, ∃ v : I → K, R *ᵥ v = M.col a := by
    intro a
    have mem : M.col a ∈ LinearMap.range R.mulVecLin := by
      rw [range_mulVecLin, span]
      exact Submodule.subset_span (Set.mem_range_self a)
    exact mem
  choose v hv using gen
  let C : Matrix I X K := Matrix.of (fun a b => v b a)
  have genM : M = R * C := by
    ext a b
    exact (congrFun (hv b) a).symm
  have trans : M = Cᵀ * Rᵀ := by
    simpa only [sym, transpose_mul] using congrArg Matrix.transpose genM
  have rest : R = Cᵀ * M.submatrix i i := by
    ext a b
    change M a (i b) = _
    have step := congrArg (fun A : Matrix X X K => A a (i b)) trans
    change M a (i b) = (Cᵀ * Rᵀ) a (i b) at step
    rw [step, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    have ht : M (i b) (i t) = M (i t) (i b) :=
      congrArg (fun A : Matrix X X K => A (i t) (i b)) sym
    simp only [transpose_apply, R, submatrix_apply, id_eq, ht]
  refine ⟨le_antisymm (rank_le_card_width _) ?_, C, by rw [← rest, ← genM]⟩
  apply hr.trans
  rw [rest]
  exact rank_mul_le_right _ _

/-- Pinning acts on the ambient matrix indices. The transported colour
vectors are linear combinations and keep all q colours. -/
theorem transport (M : Matrix X X K) (sym : Mᵀ = M)
    (i j : I → X) (h : (M.submatrix j i).rank = Fintype.card I)
    (r : M.rank ≤ Fintype.card I) (L : Matrix X Q K) :
    ∃ L' : Matrix I Q K, L'ᵀ * M.submatrix i i * L' = Lᵀ * M * L := by
  obtain ⟨_, C, hc⟩ := principal_restriction M sym i j h r
  refine ⟨C * L, ?_⟩
  have eq := congrArg (fun A : Matrix X X K => Lᵀ * A * L) hc
  simpa only [transpose_mul, Matrix.mul_assoc] using eq.symm

end SameBasis

/-!
The contraction step from (4) to (5) in OpenGoat Note 112.
The tensor equality is used after applying an arbitrary linear functional
to its second factor. The index permutation exchanges hyperbolic partners.
-/

namespace SameBasis

/-- Two injective linear maps with cancelling contractions differ by a
unique linear isomorphism. The basis and its pairing permutation are explicit. -/
theorem intertwiner {K V W J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [Fintype J]
    (e : Module.Basis J K V) (p : Equiv.Perm J)
    (A B : V →ₗ[K] W) (ha : Function.Injective A) (hb : Function.Injective B)
    (contract : ∀ l : W →ₗ[K] K,
      (∑ j, l (A (e (p j))) • A (e j)) +
      (∑ j, l (B (e (p j))) • B (e j)) = 0) :
    ∃! T : V ≃ₗ[K] V, ∀ v, A v = B (T v) := by
  classical
  obtain ⟨g, hg⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have left (v : V) : g (A v) = v := LinearMap.congr_fun hg v
  let l := fun i => (e.coord (p i)).comp g
  let t (i : J) := -(∑ j, l i (B (e (p j))) • e j)
  have eq (i : J) : A (e i) = B (t i) := by
    have eval (j : J) : l i (A (e (p j))) = if j = i then 1 else 0 := by
      simp [l, left, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have key := contract (l i)
    simp only [eval, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at key
    simpa only [t, map_neg, map_sum, map_smul] using eq_neg_of_add_eq_zero_left key
  let T : V →ₗ[K] V := e.constr K t
  have move : A = B.comp T := by
    apply e.ext
    intro i
    simpa only [LinearMap.comp_apply, T, Module.Basis.constr_basis] using eq i
  have link (v : V) : A v = B (T v) := LinearMap.congr_fun move v
  have inj : Function.Injective T := by
    intro v w vw
    exact ha (by rw [link v, link w, vw])
  let D := LinearEquiv.ofBijective T ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨D, link, ?_⟩
  intro E hE
  ext v
  exact hb ((hE v).symm.trans (link v))

end SameBasis

/-!
Symmetry of signed flips, OpenGoat 690fceb9b4d2, Note 112 section 4.

Here C is the injective linear combination of signed insertion and deletion
operators and Z is the parity involution. We start at the intertwining identity
(5). We do not assume any isometry property of the map T.
-/

open Matrix

namespace SameBasis

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I]
  {C : V →ₗ[K] Matrix I I K} {M Z : Matrix I I K} {T : V → V}

/-- The transpose constraint on every flip of a nonsingular principal restriction. -/
theorem transpose_constraint (σ : K) (inj : Function.Injective C)
    (hu : IsUnit M) (hm : Mᵀ = M) (hz : Zᵀ = Z)
    (parity : Z * M = σ • (M * Z))
    (odd : ∀ v, Z * C v * Z = -(C v))
    (inter : ∀ v, Z * C v * M = M * (C (T v))ᵀ) (v : V) :
    T (T v) = (-σ) • v := by
  have tr : M * (C v)ᵀ * Z = C (T v) * M := by
    simpa only [transpose_mul, transpose_transpose, hm, hz, mul_assoc]
      using congrArg Matrix.transpose (inter v)
  have ant : Z * (C v)ᵀ * Z = -((C v)ᵀ) := by
    simpa only [transpose_mul, transpose_neg, hz, mul_assoc]
      using congrArg Matrix.transpose (odd v)
  apply inj
  apply Matrix.transpose_injective
  apply hu.mul_left_cancel
  calc
    M * (C (T (T v)))ᵀ = Z * C (T v) * M := (inter (T v)).symm
    _ = Z * (M * (C v)ᵀ * Z) := by rw [mul_assoc, tr]
    _ = (Z * M) * (C v)ᵀ * Z := by simp only [mul_assoc]
    _ = (σ • (M * Z)) * (C v)ᵀ * Z := by rw [parity]
    _ = σ • (M * (Z * (C v)ᵀ * Z)) := by simp only [smul_mul_assoc, mul_assoc]
    _ = M * (C ((-σ) • v))ᵀ := by
      rw [ant, map_smul, transpose_smul, neg_smul, mul_neg, smul_neg,
          mul_neg, mul_smul_comm]

/-- Conjugating the square already forces the negative multiplier. -/
theorem flip_square (q : V → K) [Nonempty I]
    (hu : IsUnit M) (odd : ∀ v, Z * C v * Z = -(C v))
    (sq : ∀ v, C v * C v = q v • (1 : Matrix I I K))
    (inter : ∀ v, Z * C v * M = M * (C (T v))ᵀ) (v : V) :
    q (T v) = -q v := by
  have h : (C (T v))ᵀ * (C (T v))ᵀ = -(q v • (1 : Matrix I I K)) := by
    apply hu.mul_left_cancel
    calc
      M * ((C (T v))ᵀ * (C (T v))ᵀ)
          = (Z * C v) * (Z * C v * M) := by
              rw [← mul_assoc, ← inter, mul_assoc (Z * C v), ← inter]
      _ = (Z * C v * Z) * C v * M := by simp only [mul_assoc]
      _ = M * -(q v • (1 : Matrix I I K)) := by
        rw [odd, neg_mul, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one]
  rw [← transpose_mul, sq, transpose_smul, transpose_one] at h
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using congrArg (fun N => N i i) h

end SameBasis

/-!
The subset recurrence in section 5 of Note 112. Once the flip pairs
are exchanged and the matrix is diagonal, the coefficient from one
insertion is forced. No square roots are used.
-/

namespace SameBasis

variable {ι K : Type*} [DecidableEq ι] [Field K]

theorem diagonal_formula (d : Finset ι → K) (t : ι → K)
    (ht : ∀ i, t i ≠ 0)
    (ins : ∀ (i : ι) (s : Finset ι), i ∉ s →
      (-1 : K) ^ (s.card + 1) * d s = t i * d (insert i s))
    (s : Finset ι) :
    d s = d ∅ * (-1 : K) ^ (s.card.choose 2) * ∏ i ∈ s, (-(t i)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    apply mul_left_cancel₀ (ht i)
    rw [← ins i s h, ih, Finset.card_insert_of_notMem h, Finset.prod_insert h,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_succ (-1 : K) s.card, pow_add]
    have e : t i * (-(t i)⁻¹) = (-1 : K) := by rw [mul_neg, mul_inv_cancel₀ (ht i)]
    calc
      _ = (t i * (-(t i)⁻¹)) * ((-1 : K) ^ s.card *
          (d ∅ * (-1 : K) ^ (s.card.choose 2) * ∏ j ∈ s, (-(t j)⁻¹))) := by
            rw [e]; ac_rfl
      _ = _ := by ac_rfl

end SameBasis

/-!
Sign counts for the real diagonal model, OpenGoat 690fceb9b4d2.

A list of bits encodes the signs of the nonzero parameters b_i, with true
meaning negative. Subsets are listed by first omitting, then including,
the head. The argument p is the parity of the number already included.
An insertion contributes sign(b_i) multiplied by (-1)^p. Thus at
p = false the sign at S is (-1)^(|S| choose 2) times the product on S.
We count the diagonal entries, without assuming a geometric realization.
-/

namespace SameBasis

def signs (p : Bool) : List Bool → List ℤ
  | [] => [1]
  | s :: t => signs p t ++
      (if s = p then signs (!p) t else (signs (!p) t).map Neg.neg)

private theorem list_neg (l : List ℤ) :
    (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem signs_length (p : Bool) (t : List Bool) :
    (signs p t).length = 2 ^ t.length := by
  induction t generalizing p with
  | nil => rfl
  | cons s t ih =>
    simp only [signs, List.length_append, List.length_cons, pow_succ]
    split <;> simp only [List.length_map, ih] <;> omega

theorem sign_value (p : Bool) (t : List Bool) :
    ∀ x ∈ signs p t, x = 1 ∨ x = -1 := by
  induction t generalizing p with
  | nil => simp [signs]
  | cons s t ih =>
    intro x h
    rw [signs, List.mem_append] at h
    rcases h with h | h
    · exact ih p x h
    split at h
    · exact ih (!p) x h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      rcases ih (!p) y hy with h | h <;> omega

/-- Two successive choices double one of the two previous signed sums,
possibly changing its sign. This avoids trigonometry and rounding. -/
theorem sum_bounds (t : List Bool) (p : Bool) :
    -(2 ^ ((t.length + 1) / 2) : ℤ) ≤ (signs p t).sum ∧
    (signs p t).sum ≤ (2 ^ ((t.length + 1) / 2) : ℤ) := by
  match t with
  | [] => cases p <;> decide
  | [s] => cases s <;> cases p <;> decide
  | s :: r :: u =>
    have i := sum_bounds u false
    have j := sum_bounds u true
    have e : (u.length + 1 + 1 + 1) / 2 = (u.length + 1) / 2 + 1 := by omega
    cases s <;> cases r <;> cases p <;>
      simp only [signs, List.length_cons, e, pow_succ, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, List.sum_append,
        list_neg] <;> omega

/-- The imbalance bound is attained by adjoining pairs of opposite signs. -/
def extreme : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | n + 2 => false :: true :: extreme n

theorem extreme_spec (n : ℕ) :
    (extreme n).length = n ∧
    (signs false (extreme n)).sum = (2 ^ ((n+1)/2) : ℤ) := by
  match n with
  | 0 => decide
  | 1 => decide
  | n + 2 =>
    obtain ⟨len, h⟩ := extreme_spec n
    have e : (n + 2 + 1) / 2 = (n+1) / 2 + 1 := by omega
    constructor
    · simp [extreme, len]
    · rw [e, pow_succ]
      simp only [extreme, signs, Bool.not_false, Bool.not_true, Bool.true_eq_false,
        ite_true, ite_false, List.sum_append, list_neg]
      rw [h]
      omega

private theorem count_identity (d : List ℤ) (h : ∀ x ∈ d, x = 1 ∨ x = -1) :
    2 * (d.count (-1) : ℤ) = (d.length : ℤ) - d.sum := by
  induction d with
  | nil => simp
  | cons a t ih =>
    have h' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h a (by simp) with rfl | rfl <;>
      simp <;> omega

/-- Include either choice of scalar sign. -/
def scaled (neg : Bool) (t : List Bool) : List ℤ :=
  if neg then (signs false t).map Neg.neg else signs false t

theorem count_formula (neg : Bool) (t : List Bool) :
    2 * ((scaled neg t).count (-1) : ℤ) =
      (2 ^ t.length : ℤ) - (if neg then -(signs false t).sum else (signs false t).sum) := by
  have hall : ∀ x ∈ scaled neg t, x = 1 ∨ x = -1 := by
    cases neg
    · exact sign_value false t
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases sign_value false t y hy with h | h <;> omega
  rw [count_identity _ hall]
  cases neg <;> simp [scaled, signs_length, list_neg]

theorem negative_bound (neg : Bool) (t : List Bool) :
    2 * ((scaled neg t).count (-1) : ℤ) ≤
      (2 ^ t.length : ℤ) + 2 ^ ((t.length+1)/2) := by
  rw [count_formula]
  have h := sum_bounds t false
  split <;> omega

theorem negative_sharp (n : ℕ) :
    2 * ((scaled true (extreme n)).count (-1) : ℤ) =
      (2 ^ n : ℤ) + 2 ^ ((n+1)/2) := by
  rw [count_formula, (extreme_spec n).1, (extreme_spec n).2]
  simp

/-- Full dimension k = 3. No such diagonal has the seven negative
directions that the eight-colour target requires. -/
theorem three_bits (neg : Bool) (t : List Bool) (h : t.length = 3) :
    (scaled neg t).count (-1) ≤ 6 := by
  have b := negative_bound neg t
  rw [h] at b
  norm_num at b
  omega

end SameBasis

/-!
The rectangular step, OpenGoat 690fceb9b4d2, Note 112 section 7.

Use real coordinates after rescaling the nonzero diagonal entries to ±1
and dropping the radical. Colours need not form a basis. Project onto
their negative coordinates and add the all-ones row. A vector killed
by this map would have nonnegative and strictly negative norm squares
for the same form unless the vector is zero.
-/

namespace SameBasis

variable {P N Q : Type*} [Fintype P] [Fintype N] [Fintype Q]

private theorem regroup (A : P → Q → ℝ) (x : Q → ℝ) (j : Q) :
    (∑ a, A a j * (∑ k, A a k * x k)) =
    ∑ k, (∑ a, A a j * A a k) * x k := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem energy (A : P → Q → ℝ) (x : Q → ℝ) :
    (∑ j, x j * (∑ a, A a j * (∑ k, A a k * x k))) =
    ∑ a, (∑ k, A a k * x k)^2 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum, mul_left_comm, mul_comm]

variable [DecidableEq Q]

/-- Every realization of J-I in normalized coordinates uses at least
q-1 negative directions. This includes rectangular colour matrices. -/
theorem rectangular_bound (A : P → Q → ℝ) (B : N → Q → ℝ)
    (pairing : ∀ j k, (∑ a, A a j * A a k) - (∑ b, B b j * B b k) =
        1 - (if j = k then 1 else 0)) :
    Fintype.card Q ≤ Fintype.card N + 1 := by
  let U : Matrix (Option N) Q ℝ := Matrix.of (fun a j =>
    match a with
    | none => 1
    | some b => B b j)
  have inj : Function.Injective U.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : ∑ k, x k = 0 := by
      simpa [U, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun hx none
    have hB (b : N) : (∑ k, B b k * x k) = 0 := congrFun hx (some b)
    have row (j : Q) : (∑ a, A a j * (∑ k, A a k * x k)) = -x j := by
      have hh : (∑ a, A a j * (∑ k, A a k * x k)) -
          (∑ b, B b j * (∑ k, B b k * x k)) = -x j := by
        rw [regroup A, regroup B, ← Finset.sum_sub_distrib]
        simp_rw [← sub_mul, pairing]
        simp [sub_mul, Finset.sum_sub_distrib, hsum, ite_mul]
      simpa [hB] using hh
    have en := energy A x
    simp_rw [row, mul_neg, ← pow_two] at en
    rw [Finset.sum_neg_distrib] at en
    have hn : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp : 0 ≤ ∑ a, (∑ k, A a k * x k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have z := le_antisymm (neg_nonneg.mp (en.symm ▸ hp)) hn
    have all := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp z
    ext j
    exact sq_eq_zero_iff.mp (all j (Finset.mem_univ _))
  simpa only [Module.finrank_pi, Fintype.card_option] using
    LinearMap.finrank_le_finrank_of_injective inj

/-- The diagonal may live on a proper h-dimensional cube, h ≤ k.
Only the number of negative directions matters for the upper bound. -/
theorem width_bound (k : ℕ) (hk : 2 ≤ k) (t : List Bool) (neg : Bool)
    (ht : t.length ≤ k)
    (A : P → Q → ℝ) (B : Fin ((scaled neg t).count (-1)) → Q → ℝ)
    (pairing : ∀ j l, (∑ a, A a j * A a l) - (∑ b, B b j * B b l) =
        1 - (if j = l then 1 else 0)) :
    Fintype.card Q ≤ 1 + 2 ^ (k-1) + 2 ^ ((k-1)/2) := by
  have cap := rectangular_bound A B pairing
  rw [Fintype.card_fin] at cap
  have h := negative_bound neg t
  have h' : 2 * (scaled neg t).count (-1) ≤ 2 ^ t.length + 2 ^ ((t.length+1)/2) := by
    exact_mod_cast h
  have x := Nat.pow_le_pow_right (n := 2) (by decide) ht
  have y := Nat.pow_le_pow_right (n := 2) (by decide) (show (t.length+1)/2 ≤ (k+1)/2 by omega)
  rw [show (k+1)/2 = (k-1)/2 + 1 by omega, pow_succ] at y
  have xx : 2 ^ k = 2 ^ (k-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

end SameBasis

/-!
Sharpness in the normalized diagonal model. We construct all q vectors
explicitly using one positive and q-1 negative coordinates. The unused
positive coordinates are zero. No choice of an orthonormal basis is needed.
-/

namespace SameBasis

/-- A regular simplex in n negative coordinates with one common positive
coordinate. This proves an entrywise realization of J-I. -/
theorem simplex (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ (A : Fin m → Option (Fin n) → ℝ) (B : Fin n → Option (Fin n) → ℝ),
      ∀ j k, (∑ a, A a j * A a k) - (∑ i, B i j * B i k) =
        1 - (if j = k then 1 else 0) := by
  let r := Real.sqrt (1 / ((n : ℝ) + 1))
  let c := Real.sqrt ((n : ℝ) / (n + 1))
  let b := (r - 1) / n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr : r ^ 2 = 1 / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hc : c ^ 2 = (n : ℝ) / (n + 1) := Real.sq_sqrt (by positivity)
  have hsum : c*c + r*r = 1 := by
    rw [← sq, ← sq, hr, hc]
    field_simp
  have hratio : c*c = n*(r*r) := by
    rw [← sq, ← sq, hr, hc]
    ring
  have hb : (n : ℝ)*b = r-1 := mul_div_cancel₀ _ hn'
  have hb2 : 2*b + n*(b*b) = -(r*r) := by
    apply mul_left_cancel₀ hn'
    linear_combination ((n : ℝ)*b+r+1)*hb + hsum - hratio
  let w (j i : Fin n) : ℝ := if i = j then 1 else 0
  have sw (j : Fin n) : ∑ i, w j i = 1 := by simp [w]
  have dot (j k : Fin n) :
      ∑ i, w j i * w k i = if j = k then 1 else 0 := by simp [w, eq_comm]
  let a₀ : Fin m := ⟨0,hm⟩
  let A (a : Fin m) (_ : Option (Fin n)) := if a = a₀ then c else 0
  let B (i : Fin n) (j : Option (Fin n)) : ℝ :=
    match j with
    | none => -r
    | some l => w l i + b
  refine ⟨A, B, ?_⟩
  intro j k
  have sumA : ∑ a, A a j * A a k = c*c := by simp [A, ite_mul]
  rw [sumA]
  cases j with
  | none =>
    cases k with
    | none =>
      simp only [B, neg_mul_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ite_true]
      linarith
    | some k =>
      simp only [B, reduceCtorEq, ite_false, ← Finset.mul_sum, Finset.sum_add_distrib,
        sw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb]
      linarith
  | some j =>
    cases k with
    | none =>
      simp only [B, reduceCtorEq, ite_false, ← Finset.sum_mul, Finset.sum_add_distrib,
        sw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb]
      linarith
    | some k =>
      simp only [B, Option.some.injEq, add_mul, mul_add, Finset.sum_add_distrib, dot]
      rw [← Finset.sum_mul, sw, ← Finset.mul_sum, sw, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

private theorem signs_partition (d : List ℤ) (h : ∀ x ∈ d, x = 1 ∨ x = -1) :
    d.count 1 + d.count (-1) = d.length := by
  induction d with
  | nil => simp
  | cons a t ih =>
    have h' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h a (by simp) with rfl | rfl <;> simp <;> omega

/-- Together with width_bound, sharp in the normalized sign-list model
at each k ≥ 2. The chosen scalar is negative. -/
theorem width_attained (k : ℕ) (hk : 2 ≤ k) :
    ∃ t : List Bool, let Q := Option (Fin ((scaled true t).count (-1)))
    ∃ (A : Fin ((scaled true t).count 1) → Q → ℝ)
      (B : Fin ((scaled true t).count (-1)) → Q → ℝ),
      t.length = k ∧ Fintype.card Q = 1 + 2 ^ (k-1) + 2 ^ ((k-1)/2) ∧
        ∀ j l, (∑ a, A a j * A a l) - (∑ i, B i j * B i l) =
          1 - (if j = l then 1 else 0) := by
  let d := scaled true (extreme k)
  have len : d.length = 2 ^ k := by simp [d, scaled, signs_length, (extreme_spec k).1]
  have ds : ∀ x ∈ d, x = 1 ∨ x = -1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rcases sign_value false (extreme k) y hy with h | h <;> omega
  have partition := signs_partition d ds
  have sharp : 2 * d.count (-1) = 2 ^ k + 2 ^ ((k+1)/2) := by
    exact_mod_cast negative_sharp k
  have p : 2 ^ ((k+1)/2) < (2 : ℕ) ^ k :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hm : 0 < d.count 1 := by omega
  have hn : 0 < d.count (-1) := by
    have pos : 0 < 2 * d.count (-1) := by rw [sharp]; positivity
    exact Nat.pos_of_mul_pos_left pos
  obtain ⟨A,B,id⟩ := simplex _ _ hm hn
  refine ⟨extreme k, A, B, (extreme_spec k).1, ?_, id⟩
  rw [Fintype.card_option, Fintype.card_fin]
  change d.count (-1) + 1 = 1 + 2 ^ (k-1) + 2 ^ ((k-1)/2)
  rw [show (k+1)/2 = (k-1)/2 + 1 by omega, pow_succ] at sharp
  have xx : 2 ^ k = 2 ^ (k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [xx] at sharp
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
    rw [Nat.mul_add, sharp]
    ring)

end SameBasis
