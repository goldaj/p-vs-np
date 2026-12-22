import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
The Alon–Tarsi certificate by a finite weighted sum.

An orientation is given by the tail and head of each indexed edge.
The excess counts even minus odd Eulerian subsets, including the empty one.
No acyclicity, regularity, or bound on the number of vertices is assumed.
-/

open Finset

noncomputable section

namespace ListCertificate

section Moments

variable {K : Type*} [Field K] [DecidableEq K]

/-- On any palette with more than n elements there are weights whose first n
moments vanish and whose moment of order n is one. Extra colours are allowed. -/
theorem weights (n : ℕ) (s : Finset K) (hs : n < s.card) :
    ∃ w : K → K, ∀ k ≤ n, ∑ x ∈ s, w x * x ^ k = if k = n then 1 else 0 := by
  induction n generalizing s with
  | zero =>
    obtain ⟨a, ha⟩ := card_pos.mp hs
    refine ⟨fun x => if x = a then 1 else 0, ?_⟩
    intro k hk
    have : k = 0 := by omega
    simp [this, ha]
  | succ n ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨b, hb⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha]; omega)
    let w : K → K := fun x =>
      if x = a then -(∑ y ∈ s.erase a, b y / (y - a)) else b x / (x - a)
    have h0 : ∑ x ∈ s, w x * x ^ 0 = 0 := by
      simp only [pow_zero, mul_one]
      rw [← sum_erase_add _ _ ha]
      have hp : (∑ x ∈ s.erase a, w x) = ∑ x ∈ s.erase a, b x / (x - a) :=
        sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
      rw [hp]
      simp [w]
    have step (k : ℕ) :
        (∑ x ∈ s, w x * x ^ (k+1)) =
          (∑ x ∈ s.erase a, b x * x ^ k) + a * (∑ x ∈ s, w x * x ^ k) := by
      have reduce : (∑ x ∈ s, (w x * (x - a)) * x ^ k) = ∑ x ∈ s.erase a, b x * x ^ k := by
        rw [← sum_erase_add _ _ ha]
        simp only [sub_self, mul_zero, zero_mul, add_zero]
        refine sum_congr rfl fun x hx => ?_
        have hne := (mem_erase.mp hx).1
        simp only [w, ite_eq_right hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
      rw [← reduce, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    refine ⟨w, ?_⟩
    intro k hk
    induction k with
    | zero => simpa using h0
    | succ k ihk =>
      have kn : k ≤ n := by omega
      rw [step, hb k kn, ihk (by omega), ite_eq_right (by omega : k ≠ n + 1)]
      simp

end Moments

section Counts

variable {V E : Type*} [Fintype E] [DecidableEq V]

def degree (s : E → V) (v : V) : ℕ := (univ.filter fun e => s e = v).card

def chosen (s t : E → V) (r : E → Bool) (e : E) : V :=
  if r e then t e else s e

/-- At every vertex the selected edges come in and go out equally often. -/
def balanced (s t : E → V) (r : E → Bool) : Prop :=
  ∀ v, (univ.filter fun e => r e = true ∧ s e = v).card =
       (univ.filter fun e => r e = true ∧ t e = v).card

/-- Reversing the selected edges preserves the outdegree vector exactly
when the selected subgraph is Eulerian. -/
theorem balanced_iff (s t : E → V) (r : E → Bool) :
    balanced s t r ↔ degree (chosen s t r) = degree s := by
  have split (p : E → V) (v : V) :
      degree p v = (univ.filter fun e => r e = true ∧ p e = v).card +
        (univ.filter fun e => r e = false ∧ p e = v).card := by
    have q := card_filter_add_card_filter_not (s := univ.filter fun e => p e = v)
      (fun e => r e = true)
    simpa [degree, filter_filter, and_comm] using q.symm
  rw [balanced, funext_iff]
  apply forall_congr'
  intro v
  rw [split, split s v]
  have yes : (univ.filter fun e => r e = true ∧ chosen s t r e = v) =
      (univ.filter fun e => r e = true ∧ t e = v) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    cases h : r e <;> simp [h, chosen]
  have no : (univ.filter fun e => r e = false ∧ chosen s t r e = v) =
      (univ.filter fun e => r e = false ∧ s e = v) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    cases h : r e <;> simp [h, chosen]
  rw [yes, no, Nat.add_right_cancel_iff, eq_comm]

variable [Fintype V] [DecidableEq E]

def size (r : E → Bool) : ℕ := (univ.filter fun e => r e = true).card

def euler (s t : E → V) : Finset (E → Bool) :=
  univ.filter fun r => degree (chosen s t r) = degree s

def excess (s t : E → V) : ℤ :=
  ((euler s t).filter fun r => size r % 2 = 0).card -
    ((euler s t).filter fun r => size r % 2 = 1).card

theorem mem_euler (s t : E → V) (r : E → Bool) : r ∈ euler s t ↔ balanced s t r := by
  simp [euler, balanced_iff]

theorem signed_sum {K : Type*} [Field K] (s t : E → V) :
    (excess s t : K) = ∑ r : E → Bool,
      if degree (chosen s t r) = degree s then (-1 : K) ^ size r else 0 := by
  rw [← sum_filter]
  change (excess s t : K) = ∑ r ∈ euler s t, (-1 : K) ^ size r
  have sign (r : E → Bool) :
      (-1 : K) ^ size r = (if size r % 2 = 0 then 1 else 0) -
        (if size r % 2 = 1 then 1 else 0) := by
    have h : (-1 : K) ^ size r = (-1 : K) ^ (size r % 2) := by
      conv_lhs => rw [← Nat.mod_add_div (size r) 2, pow_add, pow_mul]
      simp
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one (size r) with he | ho <;> simp [*]
  simp_rw [sign]
  rw [sum_sub_distrib, sum_boole, sum_boole]
  simp [excess]

omit [DecidableEq E] in
theorem degree_sum (s : E → V) : ∑ v, degree s v = Fintype.card E := by
  simpa [degree] using (sum_fiberwise (univ : Finset E) s (fun _ => (1 : ℕ)))

omit [DecidableEq E] in
theorem lower_site {f g : E → V} (hne : degree f ≠ degree g) :
    ∃ v, degree f v < degree g v := by
  by_contra no
  have ge (v : V) : degree g v ≤ degree f v := Nat.le_of_not_gt fun h => no ⟨v, h⟩
  apply hne
  funext v
  apply Nat.le_antisymm _ (ge v)
  apply Nat.le_of_not_gt
  intro hv
  have h := sum_lt_sum (s := (univ : Finset V))
    (f := degree g) (g := degree f) (fun u _ => ge u) ⟨v, mem_univ _, hv⟩
  simp only [degree_sum, lt_self_iff_false] at h

end Counts

section Expansion

variable {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

omit [Fintype V] [DecidableEq V] in
/-- Expand the edge product by choosing one endpoint from each factor. -/
theorem expand_edges (s t : E → V) (x : V → K) :
    (∏ e, (x (s e) - x (t e))) =
      ∑ r : E → Bool, (-1 : K) ^ size r * ∏ e, x (chosen s t r e) := by
  let z : E → Bool → K := fun e b => (if b then -1 else 1) * x (if b then t e else s e)
  have he (e) : x (s e) - x (t e) = ∑ b, z e b := by
    rw [Fintype.sum_bool]
    simp [z, sub_eq_add_neg, add_comm]
  simp_rw [he]
  rw [Fintype.prod_sum z]
  refine sum_congr rfl fun r _ => ?_
  unfold z
  rw [prod_mul_distrib, ← prod_filter]
  simp [size, chosen]

omit [DecidableEq E] in
/-- Group repeated endpoint factors at each vertex. -/
theorem gather (a : E → V) (x : V → K) :
    (∏ e, x (a e)) = ∏ v, x v ^ degree a v := by
  simpa [degree] using (prod_fiberwise' (univ : Finset E) a x).symm

omit [DecidableEq E] in
/-- Summing a monomial on the product of the lists factors into vertex moments. -/
theorem weighted_product (a : E → V) (L : V → Finset K) (w : V → K → K) :
    (∑ c : (v : V) → ↥(L v),
      (∏ v, w v (c v)) * ∏ e, (c (a e)).val) =
        ∏ v, ∑ z ∈ L v, w v z * z ^ degree a v := by
  have hc (v : V) : (∑ z ∈ L v, w v z * z ^ degree a v) =
      ∑ z : ↥(L v), w v z * z.val ^ degree a v := by
    exact (Finset.sum_coe_sort (L v) (fun z => w v z * z ^ degree a v)).symm
  simp_rw [hc]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [prod_mul_distrib, gather a (fun v => (c v).val)]

/-- A weighted sum of edge products isolates the signed Eulerian count.
Only degrees at most the outdegree are prescribed at a vertex. -/
theorem coefficient_identity (s t : E → V) (L : V → Finset K) (w : V → K → K)
    (hw : ∀ v, ∀ k ≤ degree s v, ∑ z ∈ L v, w v z * z ^ k =
      if k = degree s v then 1 else 0) :
    (∑ c : (v : V) → ↥(L v), (∏ v, w v (c v)) *
      ∏ e, ((c (s e)).val - (c (t e)).val)) = (excess s t : K) := by
  let W := fun c : (v : V) → ↥(L v) => ∏ v, w v (c v)
  have he (c : (v : V) → ↥(L v)) :
      (∏ e, ((c (s e)).val - (c (t e)).val)) =
        ∑ r : E → Bool, (-1 : K) ^ size r * ∏ e, (c (chosen s t r e)).val :=
    expand_edges s t (fun v => (c v).val)
  simp_rw [he, mul_sum]
  rw [sum_comm, signed_sum]
  refine sum_congr rfl fun r _ => ?_
  let a := chosen s t r
  calc
    _ = (-1 : K) ^ size r *
        ∑ c : (v : V) → ↥(L v), W c * ∏ e, (c (a e)).val := by
          rw [mul_sum]
          exact sum_congr rfl fun c _ => mul_left_comm _ _ _
    _ = _ := by
      unfold W
      rw [weighted_product]
      by_cases eq : degree a = degree s
      · change _ = if degree a = degree s then _ else _
        rw [ite_eq_left eq, eq]
        simp [hw]
      · obtain ⟨v, hv⟩ := lower_site eq
        have h0 := hw v _ hv.le
        rw [ite_eq_right hv.ne] at h0
        change _ = if degree a = degree s then _ else _
        rw [ite_eq_right eq, prod_eq_zero (mem_univ v) h0, mul_zero]

/-- Alon–Tarsi for arbitrary field-valued lists, with a separate size bound at each vertex. -/
theorem color_lists [DecidableEq K] (s t : E → V) (L : V → Finset K)
    (room : ∀ v, degree s v < (L v).card) (hn : (excess s t : K) ≠ 0) :
    ∃ c : V → K, (∀ v, c v ∈ L v) ∧ ∀ e, c (s e) ≠ c (t e) := by
  classical
  choose w hw using fun v => weights (degree s v) (L v) (room v)
  by_contra no
  apply hn
  rw [← coefficient_identity s t L w hw]
  refine sum_eq_zero fun c _ => ?_
  have bad : ∃ e, (c (s e)).val = (c (t e)).val := by
    by_contra h
    exact no ⟨fun v => (c v).val, fun v => (c v).property, fun e he => h ⟨e, he⟩⟩
  obtain ⟨e, he⟩ := bad
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ e) (sub_eq_zero.mpr he))

end Expansion

section Consequences

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Retain the integer excess, even when it would vanish after reduction to a small field.
Only the colours occurring in the lists have to be encoded. -/
theorem integer_lists {A : Type*} (s t : E → V) (L : V → Finset A)
    (room : ∀ v, degree s v < (L v).card) (hn : excess s t ≠ 0) :
    ∃ c : V → A, (∀ v, c v ∈ L v) ∧ ∀ e, c (s e) ≠ c (t e) := by
  classical
  let U := univ.biUnion L
  let code : ↥U → ℚ := fun z => ((Fintype.equivFin ↥U z).val : ℚ)
  have hc : Function.Injective code := by
    intro a b h
    exact (Fintype.equivFin ↥U).injective (Fin.ext (Nat.cast_injective (R := ℚ) h))
  let enc : A → ℚ := fun a => if ha : a ∈ U then code ⟨a, ha⟩ else 0
  have inj (v : V) : Set.InjOn enc (↑(L v)) := by
    intro a ha b hb he
    have hu : a ∈ U := mem_biUnion.mpr ⟨v, mem_univ _, ha⟩
    have hv : b ∈ U := mem_biUnion.mpr ⟨v, mem_univ _, hb⟩
    simp only [enc, hu, hv, dite_true] at he
    exact congrArg Subtype.val (hc he)
  let M := fun v => (L v).image enc
  have large (v : V) : degree s v < (M v).card := by
    unfold M
    rw [card_image_iff.mpr (inj v)]
    exact room v
  obtain ⟨x, hx, ne⟩ := color_lists s t M large (Int.cast_ne_zero.mpr hn)
  choose c hmem hc' using fun v => mem_image.mp (hx v)
  refine ⟨c, hmem, fun e he => ne e ?_⟩
  rw [← hc', ← hc', he]

theorem three_lists {A : Type*} (s t : E → V) (L : V → Finset A)
    (lists : ∀ v, (L v).card = 3) (out : ∀ v, degree s v ≤ 2) (hn : excess s t ≠ 0) :
    ∃ c : V → A, (∀ v, c v ∈ L v) ∧ ∀ e, c (s e) ≠ c (t e) :=
  integer_lists s t L (fun v => by rw [lists]; exact Nat.lt_succ_of_le (out v)) hn

def root (i : Fin 3) : ZMod 7 := if i = 0 then 1 else if i = 1 then 2 else 4

theorem cube_roots : ∀ x : ZMod 7, x ^ 3 = 1 ↔ ∃ i : Fin 3, x = root i := by decide

theorem edge_roots : ∀ i j : Fin 3,
    (root i) ^ 2 + root i * root j + (root j) ^ 2 = 0 ↔ i ≠ j := by decide

def equations (s t : E → V) (x : V → ZMod 7) : Prop :=
  (∀ v, x v ^ 3 = 1) ∧
  ∀ e, x (s e) ^ 2 + x (s e) * x (t e) + x (t e) ^ 2 = 0

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Exact equivalence for any indexed edge family, with no outdegree hypothesis. -/
theorem encoding (s t : E → V) :
    (∃ c : V → Fin 3, ∀ e, c (s e) ≠ c (t e)) ↔ ∃ x, equations s t x := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨fun v => root (c v), fun v => (cube_roots _).mpr ⟨c v, rfl⟩,
      fun e => (edge_roots _ _).mpr (h e)⟩
  · rintro ⟨x, hv, he⟩
    choose c hc using fun v => (cube_roots _).mp (hv v)
    exact ⟨c, fun e => (edge_roots _ _).mp (by simpa only [hc] using he e)⟩

/-- Feed the integer parity imbalance directly to the quadratic encoding over ZMod 7. -/
theorem encoded_of_excess (s t : E → V)
    (out : ∀ v, degree s v ≤ 2) (hn : excess s t ≠ 0) :
    ∃ x, equations s t x := by
  obtain ⟨c, _, hc⟩ :=
    three_lists s t (fun _ => (univ : Finset (Fin 3))) (fun _ => by simp) out hn
  exact (encoding s t).mp ⟨c, hc⟩

end Consequences

section Cancellation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- At uniform outdegree two, a permutation negating the edge product
forces cancellation over the integers. -/
theorem cancel (s t : E → V) (out : ∀ v, degree s v = 2) (π : Equiv.Perm V)
    (anti : ∀ x : V → ℚ,
      (∏ e, (x (π (s e)) - x (π (t e)))) = - ∏ e, (x (s e) - x (t e))) :
    excess s t = 0 := by
  let U : Finset ℚ := {0, 1, 2}
  obtain ⟨w, hw⟩ := weights 2 U (by decide)
  let F := fun c : V → ↥U =>
    (∏ v, w (c v)) * ∏ e, ((c (s e)).val - (c (t e)).val)
  let ρ : Equiv.Perm (V → ↥U) :=
    ⟨fun c v => c (π v), fun c v => c (π.symm v),
      fun c => by funext v; simp, fun c => by funext v; simp⟩
  have neg (c : V → ↥U) : F (ρ c) = -F c := by
    change (∏ v, w (c (π v))) *
      (∏ e, ((c (π (s e))).val - (c (π (t e))).val)) = -F c
    rw [Equiv.prod_comp π (fun v => w (c v)), anti (fun v => (c v).val), mul_neg]
  have h : (∑ c, F c) = (excess s t : ℚ) :=
    coefficient_identity s t (fun _ => U) (fun _ => w)
      (fun v => by rw [out]; exact hw)
  have he : (excess s t : ℚ) = -(excess s t : ℚ) := by
    calc
      _ = ∑ c, F (ρ c) := by rw [Equiv.sum_comp ρ F, h]
      _ = -(∑ c, F c) := by simp_rw [neg, sum_neg_distrib]
      _ = _ := by rw [h]
  rw [← Int.cast_neg] at he
  have hz : excess s t = -excess s t := Int.cast_injective he
  omega

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem reorient_product (s t : E → V) (r : E → Bool) (x : V → ℚ) :
    (∏ e, (x (chosen s t r e) - x (chosen t s r e))) =
      (-1 : ℚ) ^ size r * ∏ e, (x (s e) - x (t e)) := by
  have he (e : E) : x (chosen s t r e) - x (chosen t s r e) =
      (if r e then -1 else 1) * (x (s e) - x (t e)) := by
    cases h : r e <;> simp [chosen, h]
  simp_rw [he]
  rw [prod_mul_distrib, ← prod_filter]
  simp [size]

/-- If one orientation of constant outdegree two has this symmetry, then
every orientation of maximum outdegree at most two has zero excess. -/
theorem cancel_all (s t : E → V) (out : ∀ v, degree s v = 2) (π : Equiv.Perm V)
    (anti : ∀ x : V → ℚ,
      (∏ e, (x (π (s e)) - x (π (t e)))) = - ∏ e, (x (s e) - x (t e)))
    (r : E → Bool) (small : ∀ v, degree (chosen s t r) v ≤ 2) :
    excess (chosen s t r) (chosen t s r) = 0 := by
  have same : degree s = degree (chosen s t r) := by
    by_contra hn
    obtain ⟨v, h⟩ := lower_site hn
    rw [out] at h
    exact (small v).not_gt h
  apply cancel _ _ (fun v => by rw [← same, out]) π
  intro x
  rw [reorient_product _ _ _ (fun v => x (π v)), reorient_product, anti, mul_neg]

end Cancellation

namespace Rook

abbrev Cell := Fin 3 × Fin 3
abbrev Arc := Bool × Cell

def tail (e : Arc) : Cell := e.2
def tip (e : Arc) : Cell :=
  if e.1 then (e.2.1 + 1, e.2.2) else (e.2.1, e.2.2 + 1)

def flipRow (v : Cell) : Cell := (-v.1, v.2)
def flipArc (e : Arc) : Arc :=
  if e.1 then (true, -e.2.1 - 1, e.2.2) else (false, -e.2.1, e.2.2)

/-- The three rows and three columns are directed triangles. The row
reflection reverses all nine vertical arcs and no horizontal arc. -/
theorem reflection (x : Cell → ℚ) :
    (∏ e, (x (flipRow (tail e)) - x (flipRow (tip e)))) =
      - ∏ e, (x (tail e) - x (tip e)) := by
  have inv : ∀ a : Arc, flipArc (flipArc a) = a := by decide
  let τ : Equiv.Perm Arc := ⟨flipArc, flipArc, inv, inv⟩
  let r : Arc → Bool := Prod.fst
  have left : ∀ e : Arc, flipRow (tail e) = chosen tail tip r (τ e) := by
    change ∀ e : Arc, flipRow (tail e) = chosen tail tip Prod.fst (flipArc e)
    decide
  have right : ∀ e : Arc, flipRow (tip e) = chosen tip tail r (τ e) := by
    change ∀ e : Arc, flipRow (tip e) = chosen tip tail Prod.fst (flipArc e)
    decide
  simp_rw [left, right]
  rw [Equiv.prod_comp τ (fun e => x (chosen tail tip r e) - x (chosen tip tail r e)),
    reorient_product, show size r = 9 by decide]
  ring

/-- A proper three-colouring exists, yet no reorientation with all
outdegrees at most two can witness it by the integer certificate. -/
theorem counterexample :
    (∃ c : Cell → Fin 3, ∀ e, c (tail e) ≠ c (tip e)) ∧
    ∀ r : Arc → Bool, (∀ v, degree (chosen tail tip r) v ≤ 2) →
      excess (chosen tail tip r) (chosen tip tail r) = 0 := by
  have inv : ∀ v : Cell, flipRow (flipRow v) = v := by decide
  exact ⟨⟨fun v => v.1 + v.2, by decide⟩,
    cancel_all tail tip (by decide) ⟨flipRow, flipRow, inv, inv⟩ reflection⟩

end Rook

end ListCertificate
