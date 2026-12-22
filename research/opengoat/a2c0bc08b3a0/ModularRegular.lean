import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic

/-!
Right translations and the modular group determinant.

For a finite p-group G and coefficients in a commutative ring of characteristic p,
the regular matrix of f has characteristic polynomial (X - C (∑ g, f g)) ^ |G|.
The group need not commute. The coefficient ring may have nilpotents.

More generally each p-subgroup gives a compression to the set of left cosets.
For polynomial coefficients modulo q+2 this holds after reduction at p dividing q+2.

The orbit argument refines Mathlib's IsPGroup.card_modEq_card_fixedPoints
by allowing a different invariant weight on each orbit.
-/

open Matrix MulAction Polynomial

noncomputable section

namespace ModularRegular

variable {p : ℕ} [Fact p.Prime] {G R : Type*} [Group G] [CommRing R]

/-- In characteristic p only singleton orbits contribute to an invariant sum. -/
theorem sum_fixed [CharP R p] (hG : IsPGroup p G)
    {A : Type*} [Fintype A] [MulAction G A] [Fintype (fixedPoints G A)]
    (w : A → R) (hw : ∀ (g : G) a, w (g • a) = w a) :
    (∑ a, w a) = ∑ a : fixedPoints G A, w a.val := by
  classical
  let q : A → Quotient (orbitRel G A) := Quotient.mk''
  let total (z : Quotient (orbitRel G A)) := ∑ x : {x // q x = z}, w x.val
  have byOrbit (a : A) : total (q a) = (Fintype.card (orbit G a) : R) * w a := by
    have hc : Fintype.card {x // q x = q a} = Fintype.card (orbit G a) := by
      simp only [q, Quotient.eq'']
      congr
    calc
      total (q a) = ∑ _x : {x // q x = q a}, w a := by
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨g, hg⟩ := Quotient.exact' x.property
        exact (congrArg w hg).symm.trans (hw g a)
      _ = _ := by simp [hc]
  calc
    (∑ a, w a) = ∑ z, total z := by
      rw [← (Equiv.sigmaFiberEquiv q).sum_comp w, Fintype.sum_sigma]
      rfl
    _ = _ := by
      refine Eq.symm (Finset.sum_bij_ne_zero (fun a _ _ => q a.val)
        (fun _ _ _ => Finset.mem_univ _)
        (fun a _ _ b _ _ h => Subtype.ext (mem_fixedPoints'.mp b.property a.val
          (Quotient.exact' h)))
        (fun z => Quotient.inductionOn z fun a _ ha => ?_) (fun a _ _ => ?_))
      · rw [byOrbit, mem_fixedPoints_iff_card_orbit_eq_one.mp a.property, Nat.cast_one, one_mul]
      · change total (q a) ≠ 0 at ha
        obtain ⟨k, hk⟩ := hG.card_orbit a
        rw [Nat.card_eq_fintype_card] at hk
        have hk0 : k = 0 := by
          by_contra hn
          apply ha
          rw [byOrbit, hk, Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow hn, zero_mul]
        have hfix : a ∈ fixedPoints G A := mem_fixedPoints_iff_card_orbit_eq_one.mpr (by rw [hk, hk0, pow_zero])
        exact ⟨⟨a, hfix⟩, Finset.mem_univ _, fun he => ha (by rw [byOrbit, he, mul_zero]), rfl⟩

variable [Fintype G] [DecidableEq G]

/-- Matrix of left convolution in the basis indexed by G. -/
def regular (f : G → R) : Matrix G G R := Matrix.of fun i j => f (i * j⁻¹)

private def shift (g : G) : Equiv.Perm G where
  toFun i := i * g⁻¹
  invFun i := i * g
  left_inv i := inv_mul_cancel_right i g
  right_inv i := mul_inv_cancel_right i g

/-- Reindex the rows and columns simultaneously by right translation. -/
@[instance_reducible] private def translations (G : Type*) [Group G] : MulAction G (Equiv.Perm G) where
  smul g σ := (shift g).permCongr σ
  one_smul σ := by
    ext i
    change σ (i * 1) * (1 : G)⁻¹ = σ i
    simp
  mul_smul g h σ := by
    ext i
    change σ (i * (g * h)) * (g * h)⁻¹ = σ (i * g * h) * h⁻¹ * g⁻¹
    simp [mul_assoc]

section
attribute [local instance] translations

/-- The permutations fixed by every translation are precisely the left multiplications. -/
private def fixedEquiv : G ≃ fixedPoints G (Equiv.Perm G) where
  toFun x := ⟨MulAction.toPermHom G G x, by
    intro g
    ext i
    change x * (i * g) * g⁻¹ = x * i
    simp [mul_assoc]⟩
  invFun σ := σ.val 1
  left_inv x := mul_one x
  right_inv σ := by
    apply Subtype.ext
    ext i
    change σ.val 1 * i = σ.val i
    have h := Equiv.congr_fun (σ.property i⁻¹) i
    change σ.val (i * i⁻¹) * (i⁻¹)⁻¹ = σ.val i at h
    simpa using h

private def term (f : G → R) (σ : Equiv.Perm G) : R :=
  ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, f (σ i * i⁻¹)

private theorem term_invariant (f : G → R) (g : G) (σ : Equiv.Perm G) :
    term f (g • σ) = term f σ := by
  unfold term
  change ((Equiv.Perm.sign ((shift g).permCongr σ) : ℤ) : R) *
    (∏ i, f (σ (i * g) * g⁻¹ * i⁻¹)) = _
  rw [Equiv.Perm.sign_permCongr]
  congr 1
  simpa only [shift, Equiv.coe_fn_symm_mk, _root_.mul_inv_rev, mul_assoc] using
    (shift g).symm.prod_comp (fun j => f (σ j * j⁻¹))

variable [CharP R p]

/-- Frobenius fixes integer signs, so this also handles characteristic two. -/
private theorem left_sign {n : ℕ} (hn : Nat.card G = p ^ n) (x : G) :
    ((Equiv.Perm.sign (MulAction.toPermHom G G x) : ℤ) : R) = 1 := by
  let ρ := MulAction.toPermHom G G
  have hs : (Equiv.Perm.sign (ρ x)) ^ (p ^ n) = 1 := by
    rw [← map_pow, ← map_pow, ← hn, pow_card_eq_one', map_one, map_one]
  rw [← map_intCast (iterateFrobenius R p n), iterateFrobenius_def,
      ← Int.cast_pow]
  change ((↑(Equiv.Perm.sign (ρ x) ^ (p ^ n)) : ℤ) : R) = 1
  rw [hs]
  simp

private theorem term_left (f : G → R) {n : ℕ} (hn : Nat.card G = p ^ n) (x : G) :
    term f (fixedEquiv x).val = (f x) ^ Fintype.card G := by
  change ((Equiv.Perm.sign (MulAction.toPermHom G G x) : ℤ) : R) * (∏ i : G, f (x * i * i⁻¹)) = _
  rw [left_sign hn]
  simp

/-- Modular group determinant, including nonabelian p-groups. -/
theorem det_regular (hG : IsPGroup p G) (f : G → R) :
    (regular f).det = (∑ x, f x) ^ Fintype.card G := by
  classical
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  rw [Matrix.det_apply']
  change (∑ σ, term f σ) = _
  rw [sum_fixed hG _ (term_invariant f), ← fixedEquiv.sum_comp]
  simp_rw [term_left f hn, ← Nat.card_eq_fintype_card, hn]
  exact (map_sum (iterateFrobenius R p n) f Finset.univ).symm

end

variable [CharP R p]

/-- The characteristic polynomial has a single formal root, with full multiplicity. -/
theorem charpoly_regular (hG : IsPGroup p G) (f : G → R) :
    (regular f).charpoly = (X - C (∑ x, f x)) ^ Fintype.card G := by
  let _ : CharP R[X] p := by
    constructor
    intro m
    rw [← map_natCast (C : R →+* R[X]), C_eq_zero, CharP.cast_eq_zero_iff R p]
  let d : G → R[X] := fun x => (if x = 1 then X else 0) - C (f x)
  have he : Matrix.charmatrix (regular f) = regular d := by
    ext i j : 1
    simp [Matrix.charmatrix_apply, diagonal_apply, regular, d, mul_inv_eq_one]
  rw [Matrix.charpoly, he, det_regular hG]
  simp [d, Finset.sum_sub_distrib, map_sum]

/-- Cayley-Hamilton followed by Frobenius kills the whole nonscalar part. -/
theorem pow_regular (hG : IsPGroup p G) (f : G → R) :
    (regular f) ^ Fintype.card G =
      algebraMap R (Matrix G G R) ((∑ x, f x) ^ Fintype.card G) := by
  have hc := (regular f).aeval_self_charpoly
  rw [charpoly_regular hG] at hc
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  rw [Nat.card_eq_fintype_card] at hn
  let _ : CharP R[X] p := by
    constructor
    intro m
    rw [← map_natCast (C : R →+* R[X]), C_eq_zero, CharP.cast_eq_zero_iff R p]
  rw [hn, ← iterateFrobenius_def, map_sub, iterateFrobenius_def, iterateFrobenius_def,
    map_sub, map_pow, map_pow, aeval_X, aeval_C] at hc
  rw [hn, map_pow]
  exact sub_eq_zero.mp hc

/-- Over a nonreduced ring the precise test is nilpotence of the augmentation. -/
theorem nilpotent_iff (hG : IsPGroup p G) (f : G → R) :
    IsNilpotent (regular f) ↔ IsNilpotent (∑ x, f x) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨Fintype.card G * k, ?_⟩
    rw [pow_mul, ← det_regular hG, ← Matrix.det_pow, hk, Matrix.det_zero]
  · rintro ⟨k, hk⟩
    refine ⟨Fintype.card G * k, ?_⟩
    rw [pow_mul, pow_regular hG, ← map_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      hk, zero_pow Fintype.card_pos.ne', map_zero]


section Blocks

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every block is a regular matrix, but different blocks may use unrelated functions. -/
def blocks (F : I → I → G → R) : Matrix (I × G) (I × G) R :=
  Matrix.of fun i j => F i.1 j.1 (i.2 * j.2⁻¹)

def compressed (F : I → I → G → R) : Matrix I I R :=
  Matrix.of fun i j => ∑ x, F i j x

private def rearrange (g : G) : Equiv.Perm (I × G) := (Equiv.refl I).prodCongr (shift g)

@[instance_reducible] private def relabel (I G : Type*) [Group G] : MulAction G (Equiv.Perm (I × G)) where
  smul g σ := (rearrange g).permCongr σ
  one_smul σ := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    change ((σ (i, x * 1)).1, (σ (i, x * 1)).2 * (1 : G)⁻¹) = _
    simp
  mul_smul g h σ := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    change ((σ (i, x * (g * h))).1, (σ (i, x * (g * h))).2 * (g * h)⁻¹) =
      ((σ (i, x * g * h)).1, (σ (i, x * g * h)).2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

attribute [local instance] relabel

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
/-- A fixed permutation sends one entire copy of G to another by a left multiplication. -/
private theorem determined (σ : fixedPoints G (Equiv.Perm (I × G))) (i : I) (x : G) :
    σ.val (i, x) = ((σ.val (i, 1)).1, (σ.val (i, 1)).2 * x) := by
  have h := Equiv.congr_fun (σ.property x⁻¹) (i, x)
  change ((σ.val (i, x * x⁻¹)).1, (σ.val (i, x * x⁻¹)).2 * (x⁻¹)⁻¹) = _ at h
  simpa using h.symm

private def liftPerm (τ : Equiv.Perm I) (a : I → G) : Equiv.Perm (I × G) :=
  Equiv.prodCongrLeft (fun _ : G => τ) *
    Equiv.prodCongrRight (fun i => MulAction.toPermHom G G (a i))

private def assemble (z : Equiv.Perm I × (I → G)) :
    fixedPoints G (Equiv.Perm (I × G)) :=
  ⟨liftPerm z.1 z.2, by
    intro g
    apply Equiv.ext
    rintro ⟨i, x⟩
    change (z.1 i, z.2 i * (x * g) * g⁻¹) = (z.1 i, z.2 i * x)
    simp [mul_assoc]⟩

private def classify : Equiv.Perm I × (I → G) ≃ fixedPoints G (Equiv.Perm (I × G)) :=
  Equiv.ofBijective assemble (by
    constructor
    · rintro ⟨τ, a⟩ ⟨υ, b⟩ h
      have hh (i : I) : (τ i, a i * 1) = (υ i, b i * 1) :=
        Equiv.congr_fun (congrArg Subtype.val h) (i, 1)
      exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (hh i))
        (funext fun i => by simpa using congrArg Prod.snd (hh i))
    · intro σ
      let u := fun i : I => (σ.val (i, 1)).1
      have onto : Function.Surjective u := by
        intro j
        obtain ⟨⟨i, x⟩, h⟩ := σ.val.surjective (j, 1)
        rw [determined σ i x] at h
        exact ⟨i, congrArg Prod.fst h⟩
      let τ := Equiv.ofBijective u (⟨Finite.injective_iff_surjective.mpr onto, onto⟩)
      refine ⟨(τ, fun i => (σ.val (i, 1)).2), Subtype.ext (Equiv.ext ?_)⟩
      rintro ⟨i, x⟩
      exact (determined σ i x).symm)

private def blockTerm (F : I → I → G → R) (σ : Equiv.Perm (I × G)) : R :=
  ((Equiv.Perm.sign σ : ℤ) : R) * ∏ x, blocks F (σ x) x

private theorem block_invariant (F : I → I → G → R) (g : G) (σ : Equiv.Perm (I × G)) :
    blockTerm F (g • σ) = blockTerm F σ := by
  unfold blockTerm
  change ((Equiv.Perm.sign ((rearrange g).permCongr σ) : ℤ) : R) *
    (∏ x, blocks F (((rearrange g).permCongr σ) x) x) = _
  rw [Equiv.Perm.sign_permCongr]
  congr 1
  refine Eq.trans ?_ ((rearrange g).symm.prod_comp (fun j => blocks F (σ j) j))
  refine Finset.prod_congr rfl ?_
  rintro ⟨i, x⟩ _
  change F (σ (i, x * g)).1 i ((σ (i, x * g)).2 * g⁻¹ * x⁻¹) =
    F (σ (i, x * g)).1 i ((σ (i, x * g)).2 * (x * g)⁻¹)
  rw [_root_.mul_inv_rev, mul_assoc]

private theorem block_sign {n : ℕ} (hn : Nat.card G = p ^ n) (τ : Equiv.Perm I) (a : I → G) :
    ((Equiv.Perm.sign (liftPerm τ a) : ℤ) : R) =
      ((Equiv.Perm.sign τ : ℤ) : R) ^ Fintype.card G := by
  let c : ℤˣ →* R := (Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)
  have he (i : I) : c (Equiv.Perm.sign (MulAction.toPermHom G G (a i))) = 1 :=
    left_sign hn (a i)
  change c (Equiv.Perm.sign (liftPerm τ a)) = c (Equiv.Perm.sign τ) ^ Fintype.card G
  rw [liftPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, map_mul, map_prod, map_prod]
  simp only [he, Finset.prod_const, Finset.card_univ, one_pow, mul_one]

private theorem block_eval {n : ℕ} (hn : Nat.card G = p ^ n)
    (F : I → I → G → R) (τ : Equiv.Perm I) (a : I → G) :
    blockTerm F (classify (τ, a)).val =
      (((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, F (τ i) i (a i)) ^ Fintype.card G := by
  change ((Equiv.Perm.sign (liftPerm τ a) : ℤ) : R) *
    (∏ x : I × G, F (τ x.1) x.1 (a x.1 * x.2 * x.2⁻¹)) = _
  rw [block_sign hn, mul_pow, Fintype.prod_prod_type, ← Finset.prod_pow]
  simp

/-- Block compression for a free p-group action. No block has to be invertible. -/
theorem det_blocks (hG : IsPGroup p G) (F : I → I → G → R) :
    (blocks F).det = (compressed F).det ^ Fintype.card G := by
  classical
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  rw [Matrix.det_apply', Matrix.det_apply']
  change (∑ σ, blockTerm F σ) = _
  rw [sum_fixed hG _ (block_invariant F), ← classify.sum_comp, Fintype.sum_prod_type]
  simp_rw [block_eval hn, ← Nat.card_eq_fintype_card, hn, ← iterateFrobenius_def,
    compressed, Matrix.of_apply, Fintype.prod_sum, Finset.mul_sum, map_sum]

theorem charpoly_blocks (hG : IsPGroup p G) (F : I → I → G → R) :
    (blocks F).charpoly = (compressed F).charpoly ^ Fintype.card G := by
  let _ : CharP R[X] p := by
    constructor
    intro m
    rw [← map_natCast (C : R →+* R[X]), C_eq_zero, CharP.cast_eq_zero_iff R p]
  let D : I → I → G → R[X] :=
    fun i j x => (if i = j ∧ x = 1 then X else 0) - C (F i j x)
  have he : Matrix.charmatrix (blocks F) = blocks D := by
    ext ⟨i, x⟩ ⟨j, y⟩ : 1
    simp [Matrix.charmatrix_apply, diagonal_apply, blocks, D, mul_inv_eq_one]
  have hc : Matrix.charmatrix (compressed F) = compressed D := by
    ext i j : 1
    by_cases h : i = j <;>
      simp [compressed, D, h, Finset.sum_sub_distrib, map_sum]
  rw [Matrix.charpoly, Matrix.charpoly, he, hc, det_blocks hG]

end Blocks

section Cosets

variable {K : Type*} [Group K] (H : Subgroup K)

private def cosetBasis : (K ⧸ H) × H ≃ K := by
  let e : (K ⧸ H) × H → K := fun z => z.1.out * z.2.val
  have rep (i : K ⧸ H) (h : H) : (QuotientGroup.mk (e (i, h)) : K ⧸ H) = i := by
    change (QuotientGroup.mk (i.out * h.val) : K ⧸ H) = i
    rw [QuotientGroup.mk_mul_of_mem _ h.property, QuotientGroup.out_eq']
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · rintro ⟨i, h⟩ ⟨j, k⟩ he
    have hij := (rep i h).symm.trans ((congrArg (QuotientGroup.mk (s := H)) he).trans (rep j k))
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  · intro x
    let i := (QuotientGroup.mk x : K ⧸ H)
    have h : i.out⁻¹ * x ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' i)
    exact ⟨(i, ⟨_, h⟩), mul_inv_cancel_left i.out x⟩

private def cosetKernel (f : K → R) (i j : K ⧸ H) (h : H) : R :=
  f (i.out * h.val * j.out⁻¹)

omit [CommRing R] in
private theorem asBlocks (f : K → R) :
    Matrix.reindex (cosetBasis H).symm (cosetBasis H).symm (regular f) =
      blocks (cosetKernel H f) := by
  ext ⟨i, x⟩ ⟨j, y⟩ : 1
  change f ((i.out * x.val) * (j.out * y.val)⁻¹) = f (i.out * (x * y⁻¹ : H).val * j.out⁻¹)
  simp [_root_.mul_inv_rev, mul_assoc]

variable [Fintype K] [DecidableEq K] [Fintype H] [Fintype (K ⧸ H)] [DecidableEq (K ⧸ H)]

/-- Any p-subgroup gives a power factorization. It need not be normal or a Sylow subgroup. -/
theorem det_cosets (hp : IsPGroup p H) (f : K → R) :
    (regular f).det =
      (Matrix.of fun i j : K ⧸ H => ∑ h : H, f (i.out * h.val * j.out⁻¹)).det ^
        Fintype.card H := by
  classical
  rw [← Matrix.det_reindex_self (cosetBasis H).symm, asBlocks, det_blocks hp]
  rfl

theorem charpoly_cosets (hp : IsPGroup p H) (f : K → R) :
    (regular f).charpoly =
      (Matrix.of fun i j : K ⧸ H => ∑ h : H, f (i.out * h.val * j.out⁻¹)).charpoly ^
        Fintype.card H := by
  classical
  rw [← Matrix.charpoly_reindex (cosetBasis H).symm, asBlocks, charpoly_blocks hp]
  rfl

/-- For a composite modulus the identity is asserted after reducing coefficients
at p, without division or an assumption of semisimplicity. -/
theorem det_mod_prime (hp : IsPGroup p H) {q : ℕ} (h : p ∣ q + 2)
    (f : K → Polynomial (ZMod (q + 2))) :
    let red := Polynomial.mapRingHom (ZMod.castHom h (ZMod p))
    red (regular f).det =
      red ((Matrix.of fun i j : K ⧸ H => ∑ y : H, f (i.out * y.val * j.out⁻¹)).det ^
        Fintype.card H) := by
  let _ : CharP (Polynomial (ZMod p)) p := by
    constructor
    intro m
    rw [← map_natCast (C : ZMod p →+* Polynomial (ZMod p)), C_eq_zero,
      CharP.cast_eq_zero_iff (ZMod p) p]
  intro red
  rw [map_pow, RingHom.map_det, RingHom.map_det]
  change (regular (fun x => red (f x))).det =
    (Matrix.of fun i j : K ⧸ H => red (∑ y : H, f (i.out * y.val * j.out⁻¹))).det ^
      Fintype.card H
  simp_rw [map_sum]
  exact det_cosets H hp (fun x => red (f x))

end Cosets
end ModularRegular
