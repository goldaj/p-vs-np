import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A real diagonal pivot from the full matchgate identities.
OpenGoat 690fceb9b4d2, same order on two consecutive blocks.

In a minimum-distance supported entry the two copies of one differing bit
have equal alternating signs. All other terms of a specific matchgate
identity vanish. Over the reals the surviving sum of squares is impossible.
No nonsingularity of the signature matrix is assumed.
-/

namespace SameBasis.Pivot

variable {ι : Type*} [LinearOrder ι]

def diff (a b : Finset ι) := (a \ b) ∪ (b \ a)

def flip (a : Finset ι) (i : ι) :=
  if i ∈ a then a.erase i else insert i a

def alt (u : Finset ι) (i : ι) : ℝ := (-1) ^ (u.filter (· < i)).card

/-- The row bits precede all column bits. Each sign counts the earlier
mismatches in the concatenation of the two ordered blocks. -/
def MGI (F : Finset ι → Finset ι → ℝ) : Prop :=
  ∀ a b c d,
    (∑ j ∈ diff a c, alt (diff a c) j * F (flip a j) b * F (flip c j) d) +
    (-1 : ℝ) ^ (diff a c).card *
    (∑ j ∈ diff b d, alt (diff b d) j * F a (flip b j) * F c (flip d j)) = 0

private theorem comm (a b : Finset ι) : diff a b = diff b a := Finset.union_comm _ _

private theorem twice (a : Finset ι) (i : ι) : flip (flip a i) i = a := by
  by_cases e : i ∈ a <;> simp [flip, e]

private theorem both (a b : Finset ι) (i : ι) :
    diff (flip a i) (flip b i) = diff a b := by
  ext j
  by_cases e : j = i
  · subst j
    by_cases h : i ∈ a <;> by_cases k : i ∈ b <;> simp [diff, flip, h, k]
  · by_cases h : i ∈ a <;> by_cases k : i ∈ b <;> simp [diff, flip, e, h, k]

private theorem erase (a b : Finset ι) (i : ι) (hi : i ∈ diff a b) :
    diff (flip a i) b = (diff a b).erase i := by
  ext j
  by_cases e : j = i
  · subst j
    by_cases h : i ∈ a <;> by_cases k : i ∈ b <;> simp [diff, flip, h, k] at hi ⊢
  · by_cases h : i ∈ a <;> simp [diff, flip, e, h]

/-- Every nonzero real symmetric signature of even support has a
simultaneous row and column pivot. -/
theorem diagonal_pivot (F : Finset ι → Finset ι → ℝ) (h : MGI F)
    (sym : ∀ a b, F a b = F b a)
    (even : ∀ a b, F a b ≠ 0 → (-1 : ℝ) ^ (diff a b).card = 1)
    (nz : ∃ a b, F a b ≠ 0) : ∃ a, F a a ≠ 0 := by
  classical
  let P := fun n : ℕ => ∃ a b, F a b ≠ 0 ∧ (diff a b).card = n
  have ex : ∃ n, P n := by
    obtain ⟨a, b, hab⟩ := nz
    exact ⟨_, a, b, hab, rfl⟩
  obtain ⟨a, b, hab, e⟩ := Nat.find_spec ex
  by_cases eq : a = b
  · exact ⟨a, by rwa [← eq] at hab⟩
  have ne : (diff a b).Nonempty := by
    by_contra emp
    apply eq
    ext x
    have hx : x ∉ diff a b := fun u => emp ⟨x,u⟩
    by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp [diff, ha, hb] at hx ⊢
  obtain ⟨i, hi⟩ := ne
  have vanish (x y : Finset ι) (lt : (diff x y).card < (diff a b).card) : F x y = 0 := by
    by_contra hn
    rw [e] at lt
    exact (Nat.not_le_of_lt lt) (Nat.find_min' ex ⟨x, y, hn, rfl⟩)
  have short (j : ι) (hj : j ∈ diff a b) (ji : j ≠ i) :
      (diff (flip (flip a i) j) b).card < (diff a b).card := by
    have hj' : j ∈ diff (flip a i) b := by
      rw [erase a b i hi]
      exact Finset.mem_erase.mpr ⟨ji,hj⟩
    rw [erase _ _ _ hj']
    apply lt_trans (Finset.card_erase_lt_of_mem hj')
    rw [erase a b i hi]
    exact Finset.card_erase_lt_of_mem hi
  have key := h (flip a i) b (flip b i) a
  rw [both, comm b a, even a b hab, one_mul] at key
  rw [Finset.sum_eq_single_of_mem i hi (by
        intro j hj ji
        rw [vanish _ _ (short j hj ji), mul_zero, zero_mul]),
      Finset.sum_eq_single_of_mem i hi (by
        intro j hj ji
        have s : (diff (flip a i) (flip b j)).card < (diff a b).card := by
          rw [← both (flip a i) (flip b j) j, twice]
          exact short j hj ji
        rw [vanish _ _ s, mul_zero, zero_mul])] at key
  rw [twice, twice, sym b a, sym (flip b i) (flip a i),
      mul_assoc, mul_assoc (alt _ _) (F (flip a i) (flip b i)), ← mul_add] at key
  have ha : alt (diff a b) i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact False.elim ((mul_ne_zero ha (add_pos_of_pos_of_nonneg
    (mul_self_pos.mpr hab) (mul_self_nonneg _)).ne') key)

end SameBasis.Pivot


namespace SameBasis.Pivot

variable {ι : Type*} [LinearOrder ι]

private theorem shorter (a c : Finset ι) (i : ι) (hi : i ∈ diff a c) :
    (diff (flip a i) c).card + 1 = (diff a c).card := by
  rw [erase a c i hi]
  exact Finset.card_erase_add_one hi

/-- Flip a bit of the first pair on both copies of a minimum odd-distance
pair of supported entries. Only that bit can have a nonzero summand. -/
private theorem isolate (F : Finset ι → Finset ι → ℝ)
    (a b c d : Finset ι) (i : ι) (hi : i ∈ diff a c)
    (hab : F a b ≠ 0) (hcd : F c d ≠ 0)
    (drop : ∀ x y, (diff x c).card + (diff y d).card + 2 =
        (diff a c).card + (diff b d).card → F x y = 0) :
    (∑ j ∈ diff a c, alt (diff a c) j * F (flip (flip a i) j) b *
        F (flip (flip c i) j) d) ≠ 0 ∧
    (∑ j ∈ diff b d, alt (diff b d) j * F (flip a i) (flip b j) *
        F (flip c i) (flip d j)) = 0 := by
  have one := shorter a c i hi
  constructor
  · rw [Finset.sum_eq_single_of_mem i hi (by
          intro j hj ji
          have hj' : j ∈ diff (flip a i) c := by
            rw [erase a c i hi]
            exact Finset.mem_erase.mpr ⟨ji,hj⟩
          have two := shorter (flip a i) c j hj'
          rw [drop (flip (flip a i) j) b (by omega), mul_zero, zero_mul]), twice, twice]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hab) hcd
  · apply Finset.sum_eq_zero
    intro j hj
    have two := shorter b d j hj
    rw [drop (flip a i) (flip b j) (by omega), mul_zero, zero_mul]

/-- The identities alone imply single parity. This proof works for
any linearly ordered wire labels and finite support indices. -/
theorem parity_distance (F : Finset ι → Finset ι → ℝ) (h : MGI F)
    (u v w z : Finset ι) (hu : F u v ≠ 0) (hw : F w z ≠ 0) :
    ((diff u w).card + (diff v z).card) % 2 = 0 := by
  classical
  by_contra ht
  let P := fun n : ℕ => ∃ a b c d, F a b ≠ 0 ∧ F c d ≠ 0 ∧
    (diff a c).card + (diff b d).card = n ∧ n % 2 ≠ 0
  have ex : ∃ n, P n := ⟨_,u,v,w,z,hu,hw,rfl,ht⟩
  obtain ⟨a,b,c,d,hab,hcd,len,odd⟩ := Nat.find_spec ex
  have drop (x y : Finset ι) (eq : (diff x c).card + (diff y d).card + 2 =
      (diff a c).card + (diff b d).card) : F x y = 0 := by
    by_contra hn
    have bad : P ((diff x c).card + (diff y d).card) := ⟨x,y,c,d,hn,hcd,rfl,by omega⟩
    have min := Nat.find_min' ex bad
    omega
  by_cases first : (diff a c).Nonempty
  · obtain ⟨i,hi⟩ := first
    obtain ⟨nz,zero⟩ := isolate F a b c d i hi hab hcd drop
    have key := h (flip a i) b (flip c i) d
    rw [both, zero, mul_zero, add_zero] at key
    exact nz key
  · have second : (diff b d).Nonempty := by
      rw [← Finset.card_pos] at first ⊢
      omega
    obtain ⟨i,hi⟩ := second
    obtain ⟨nz,zero⟩ := isolate (fun x y => F y x) b a d c i hi hab hcd
      (fun x y eq => drop y x (by omega))
    have key := h a (flip b i) c (flip d i)
    rw [both, zero, zero_add] at key
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz key

end SameBasis.Pivot

/-!
A direct determinant obstruction for the three-bit question.
Each parity block is 4 by 4. Sixteen matchgate identities give a signed
pairing between the two nonzero blocks, without a rank assumption.
We use the row and column order (empty, 23, 13, 12) followed by the
four complements, with wire labels starting at one in this comment.
-/

open Matrix

namespace SameBasis.Pivot.Three

abbrev Bits := Finset (Fin 3)
abbrev Four := Fin 4
abbrev Eight := Fin 4 ⊕ Fin 4

def E : Four → Bits := ![∅,{1,2},{0,2},{0,1}]
def O : Four → Bits := ![Finset.univ,{0},{1},{2}]
def idx : Eight → Bits := Sum.elim E O

def block (F : Bits → Bits → ℝ) (r c : Four → Bits) : Matrix Four Four ℝ :=
  Matrix.of fun i j => F (r i) (c j)

def table (F : Bits → Bits → ℝ) : Matrix Eight Eight ℝ :=
  Matrix.of fun i j => F (idx i) (idx j)

private def d : Four → ℝ := ![1,-1,1,-1]
private def perm : Fin 3 → Four → Four :=
  ![![1,0,3,2],![2,3,0,1],![3,2,1,0]]
private def col : Fin 3 → Four := ![1,2,3]

/-- Three mismatches contribute alternating signs in wire order. -/
private theorem full (f g : Fin 3 → ℝ) :
    (∑ j, alt Finset.univ j * f j * g j) =
      f 0 * g 0 - f 1 * g 1 + f 2 * g 2 := by
  have c₀ : (Finset.univ.filter (· < (0 : Fin 3))).card = 0 := by decide
  have c₁ : (Finset.univ.filter (· < (1 : Fin 3))).card = 1 := by decide
  have c₂ : (Finset.univ.filter (· < (2 : Fin 3))).card = 2 := by decide
  rw [Fin.sum_univ_three]
  unfold alt
  rw [c₀, c₁, c₂]
  ring

private theorem matching :
    ∀ i : Four, diff (E i) (O i) = Finset.univ ∧
      ∀ a : Fin 3, flip (E i) a = O (perm a i) ∧ flip (O i) a = E (perm a i) := by
  decide

private theorem adjacent :
    ∀ i j : Four, i ≠ j →
      ∃ a : Fin 3, diff (E i) (O j) = {a} ∧ flip (E i) a = O j ∧ flip (O j) a = E i := by
  decide

/-- Two possible choices of column parity order. -/
def column_pair (L R : Four → Bits) : Prop :=
  diff (R 0) (L 0) = Finset.univ ∧
  ∀ a : Fin 3, flip (R 0) a = L (col a) ∧ flip (L 0) a = R (col a)

def scalar (X Y : Matrix Four Four ℝ) :=
  X 0 0 * Y 0 0 - X 1 0 * Y 1 0 + X 2 0 * Y 2 0 - X 3 0 * Y 3 0

/-- D = diag(1,-1,1,-1). Only the mismatch identities based at
(E i,R 0) and (O j,L 0) are needed. -/
private theorem pairing (F : Bits → Bits → ℝ) (h : MGI F)
    (L R : Four → Bits) (hLR : column_pair L R) :
    let X := block F E L
    let Y := block F O R
    X * diagonal d * Yᵀ = scalar X Y • diagonal d := by
  intro X Y
  ext i j
  have key := h (E i) (R 0) (O j) (L 0)
  rw [hLR.1, full (fun u => F (E i) (flip (R 0) u))
    (fun u => F (O j) (flip (L 0) u))] at key
  simp only [fun a => (hLR.2 a).1, fun a => (hLR.2 a).2] at key
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases ij : i = j
  · subst j
    rw [(matching i).1, full (fun u => F (flip (E i) u) (R 0))
      (fun u => F (flip (O i) u) (L 0))] at key
    simp only [fun a => ((matching i).2 a).1, fun a => ((matching i).2 a).2,
      Finset.card_univ, Fintype.card_fin] at key
    change Y (perm 0 i) 0 * X (perm 0 i) 0 - Y (perm 1 i) 0 * X (perm 1 i) 0 +
      Y (perm 2 i) 0 * X (perm 2 i) 0 + (-1 : ℝ)^3 *
      (X i 1 * Y i 1 - X i 2 * Y i 2 + X i 3 * Y i 3) = 0 at key
    fin_cases i <;> norm_num [d, scalar, perm] at key ⊢ <;> linear_combination key
  · obtain ⟨a, ha, he, ho⟩ := adjacent i j ij
    have sa : alt {a} a = 1 := by
      have empty : (({a} : Bits).filter (· < a)) = ∅ := by
        ext x
        simp
        exact fun e => e.ge
      simp [alt, empty]
    rw [ha, Finset.sum_singleton, sa, he, ho, Finset.card_singleton] at key
    change 1 * Y j 0 * X i 0 + (-1 : ℝ)^1 *
      (X i 1 * Y j 1 - X i 2 * Y j 2 + X i 3 * Y j 3) = 0 at key
    norm_num [d, ij]
    linear_combination key

theorem block_det (F : Bits → Bits → ℝ) (h : MGI F)
    (L R : Four → Bits) (hLR : column_pair L R) :
    let X := block F E L
    let Y := block F O R
    X.det * Y.det = (scalar X Y) ^ 4 := by
  intro X Y
  have eq := congrArg Matrix.det (pairing F h L R hLR)
  have ds : (diagonal d).det = 1 := by
    rw [det_diagonal, Fin.prod_univ_four]
    norm_num [d]
  rw [det_mul, det_mul, det_transpose, det_smul, ds, Fintype.card_fin,
    mul_one, mul_one] at eq
  exact eq

end SameBasis.Pivot.Three

namespace SameBasis.Pivot.Three

/-- Single parity in block form, with no symmetry assumption. -/
def parity (F : Bits → Bits → ℝ) : Prop :=
  (block F E O = 0 ∧ block F O E = 0) ∨ (block F E E = 0 ∧ block F O O = 0)

private theorem parity_of_mgi (F : Bits → Bits → ℝ) (h : MGI F) : parity F := by
  have ee : ∀ i j, (diff (E i) (E j)).card % 2 = 0 := by decide
  have oo : ∀ i j, (diff (O i) (O j)).card % 2 = 0 := by decide
  have eo : ∀ i j, (diff (E i) (O j)).card % 2 = 1 := by decide
  have oe : ∀ i j, (diff (O i) (E j)).card % 2 = 1 := by decide
  by_cases pos : ∃ i j, F (E i) (E j) ≠ 0
  · obtain ⟨i,j,hij⟩ := pos
    left
    constructor
    · ext k l
      change F (E k) (O l) = 0
      by_contra hn
      have := parity_distance F h _ _ _ _ hij hn
      have h₁ := ee i k
      have h₂ := eo j l
      omega
    · ext k l
      change F (O k) (E l) = 0
      by_contra hn
      have := parity_distance F h _ _ _ _ hij hn
      have h₁ := eo i k
      have h₂ := ee j l
      omega
  by_cases pos' : ∃ i j, F (O i) (O j) ≠ 0
  · obtain ⟨i,j,hij⟩ := pos'
    left
    constructor
    · ext k l
      change F (E k) (O l) = 0
      by_contra hn
      have := parity_distance F h _ _ _ _ hij hn
      have h₁ := oe i k
      have h₂ := oo j l
      omega
    · ext k l
      change F (O k) (E l) = 0
      by_contra hn
      have := parity_distance F h _ _ _ _ hij hn
      have h₁ := oo i k
      have h₂ := oe j l
      omega
  right
  constructor
  · ext i j
    exact not_ne_iff.mp (fun h => pos ⟨i,j,h⟩)
  · ext i j
    exact not_ne_iff.mp (fun h => pos' ⟨i,j,h⟩)

private theorem det_swap :
    (fromBlocks (0 : Matrix Four Four ℝ) (1 : Matrix Four Four ℝ)
      (1 : Matrix Four Four ℝ) (0 : Matrix Four Four ℝ)).det = 1 := by
  let I : Matrix Four Four ℝ := 1
  let Z : Matrix Four Four ℝ := 0
  have fac : fromBlocks Z I I Z = fromBlocks I I Z I * fromBlocks I Z (-I) I *
      fromBlocks I I Z I * fromBlocks (-I) Z Z I := by
    simp [fromBlocks_multiply, I, Z]
  change (fromBlocks Z I I Z).det = 1
  rw [fac, det_mul, det_mul, det_mul]
  unfold Z
  rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
  norm_num [det_neg, I]

/-- Every three-bit same-order matchgate table has
fourth-power determinant. The two orientations use the same pairing. -/
theorem det_fourth (F : Bits → Bits → ℝ) (h : MGI F) :
    ∃ a : ℝ, (table F).det = a^4 := by
  have parts : table F = fromBlocks (block F E E) (block F E O)
      (block F O E) (block F O O) := by
    ext i j
    cases i <;> cases j <;> rfl
  rcases parity_of_mgi F h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [parts, hl, hr, det_fromBlocks_zero₂₁]
    exact ⟨_, block_det F h E O (by unfold column_pair; decide)⟩
  · rw [parts, hl, hr]
    have fac : fromBlocks (0 : Matrix Four Four ℝ) (block F E O)
        (block F O E) (0 : Matrix Four Four ℝ) =
        fromBlocks (block F E O) (0 : Matrix Four Four ℝ)
          (0 : Matrix Four Four ℝ) (block F O E) *
        fromBlocks (0 : Matrix Four Four ℝ) (1 : Matrix Four Four ℝ)
          (1 : Matrix Four Four ℝ) (0 : Matrix Four Four ℝ) := by
      simp [fromBlocks_multiply]
    rw [fac, det_mul, det_swap, mul_one, det_fromBlocks_zero₂₁]
    exact ⟨_, block_det F h O E (by unfold column_pair; decide)⟩

def target : Matrix Eight Eight ℝ := Matrix.of (fun _ _ => 1) - 1

private theorem target_det : target.det = -7 := by
  let u := fun _ : Eight => (-1 : ℝ)
  let v := fun _ : Eight => (1 : ℝ)
  have ht : target = -(1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    simp [target, Matrix.mul_apply, u, v, replicateCol, replicateRow]
    ring
  rw [ht, det_neg, det_one_add_replicateCol_mul_replicateRow]
  norm_num [u, v, dotProduct, Fintype.card_sum]

/-- The actual eight-colour exclusion. Even nonsymmetric recognizers
fail, provided the same colour matrix is used on both sides. -/
theorem no_eight (F : Bits → Bits → ℝ) (h : MGI F)
    (L : Matrix Eight Eight ℝ) : Lᵀ * table F * L ≠ target := by
  intro bad
  obtain ⟨a, ha⟩ := det_fourth F h
  have e := congrArg Matrix.det bad
  rw [det_mul, det_mul, det_transpose, ha, target_det] at e
  have nn : 0 ≤ L.det * a^4 * L.det := by
    rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (by simpa only [show (4 : ℕ) = 2*2 from rfl, pow_mul] using sq_nonneg (a^2))
  rw [e] at nn
  norm_num at nn

end SameBasis.Pivot.Three

/-- Standalone statement for a prospective OpenGoat proof task. -/
theorem SameBasis.three_bit_obstruction :
    ∀ (F : Finset (Fin 3) → Finset (Fin 3) → ℝ),
      let D := fun a b : Finset (Fin 3) => (a \ b) ∪ (b \ a)
      let f := fun (a : Finset (Fin 3)) (i : Fin 3) => if i ∈ a then a.erase i else insert i a
      let s := fun (u : Finset (Fin 3)) (i : Fin 3) => (-1 : ℝ) ^ (u.filter (· < i)).card
      (∀ a b c d,
        (∑ j ∈ D a c, s (D a c) j * F (f a j) b * F (f c j) d) +
        (-1 : ℝ) ^ (D a c).card *
        (∑ j ∈ D b d, s (D b d) j * F a (f b j) * F c (f d j)) = 0) →
      let I := Fin 4 ⊕ Fin 4
      let e : I → Finset (Fin 3) := Sum.elim ![∅,{1,2},{0,2},{0,1}] ![Finset.univ,{0},{1},{2}]
      let M := Matrix.of fun i j => F (e i) (e j)
      (∃ x : ℝ, M.det = x^4) ∧
      ∀ L : Matrix I I ℝ, L.transpose * M * L ≠ Matrix.of (fun _ _ => (1 : ℝ)) - 1 := by
  intro F D f s h I e M
  exact ⟨SameBasis.Pivot.Three.det_fourth F h, SameBasis.Pivot.Three.no_eight F h⟩
