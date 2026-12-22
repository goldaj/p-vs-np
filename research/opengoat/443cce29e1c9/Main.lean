import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

open Finset

namespace Spacing

abbrev R := Fin 25
abbrev C := Fin 14
abbrev Family := R → Finset C

def spaced (f : Family) : Prop := ∀ i j, i ≠ j → 2 ≤ (f i \ f j).card

variable {f : Family}

/-- If two rows share their core, a row of size core + 2 cannot share any other point. -/
theorem unique (h : spaced f) {i j : R} {A : Finset C}
    (hi : A ⊆ f i) (hj : A ⊆ f j) (hn : (f i).card = A.card + 2)
    {r : C} (hr : r ∈ f i \ A) (hrj : r ∈ f j) : i = j := by
  by_contra hij
  have hd := h i j hij
  rw [card_sdiff] at hd
  have inc : insert r A ⊆ f j ∩ f i :=
    insert_subset (mem_inter.mpr ⟨hrj, (mem_sdiff.mp hr).1⟩) (subset_inter hj hi)
  have hc := card_le_card inc
  rw [card_insert_of_notMem (mem_sdiff.mp hr).2] at hc
  omega

/-- Each row in X contributes two fresh points off the core A. -/
theorem pair_count (h : spaced f) (X : Finset R) (A : Finset C)
    (core : ∀ i ∈ X, A ⊆ f i) (size : ∀ i ∈ X, (f i).card = A.card + 2) :
    (X.biUnion fun i => f i \ A).card = X.card * 2 := by
  have hd : Set.PairwiseDisjoint (↑X : Set R) (fun i => f i \ A) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun _ hri hrj =>
      hij (unique h (core i hi) (core j hj) (size i hi) hri (mem_sdiff.mp hrj).1)
  have hcard (i) (hi : i ∈ X) : (f i \ A).card = 2 := by
    rw [card_sdiff_of_subset (core i hi), size i hi, Nat.add_sub_cancel_left]
  calc
    _ = ∑ _r ∈ X.biUnion (fun i => f i \ A), (1 : ℕ) := by simp
    _ = ∑ _i ∈ X, (2 : ℕ) := by
      rw [sum_biUnion hd]
      exact sum_congr rfl fun i hi => by simp [hcard i hi]
    _ = _ := by simp

/-- Count incidences on a specified rectangle by rows or by columns. -/
theorem incidences (f : Family) (X : Finset R) (A : Finset C) :
    (∑ r ∈ A, (X.filter fun i => r ∈ f i).card) = ∑ i ∈ X, (f i ∩ A).card := by
  calc
    _ = ∑ r ∈ A, ∑ i ∈ X, if r ∈ f i then 1 else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext r
      simp [and_comm]

end Spacing

theorem OG.S4c815ad073116f9767e92d7ca8eb2f3c : ∀ (f : Fin 25 → Finset (Fin 14)) (x y : Fin 14),
let U (r : Fin 14) := Finset.univ.filter fun i => r ∈ f i
let T := Finset.univ.filter fun i => (f i).card = 3
let F := Finset.univ.filter fun i => (f i).card = 4
let V := (Finset.univ : Finset (Fin 14)) \ {x,y}
let s := ∑ r ∈ V, (U r).card
(∀ i j, i ≠ j → 2 ≤ (f i \ f j).card) → x ≠ y → (∀ r ∈ V, (U r).card ≤ 6) → T.card ≤ 8 →
(U x ∩ T).card = 2 → (U y ∩ T).card = 2 → ((U x ∩ U y) ∩ F).card = 4 → (∀ i, x ∉ f i → y ∉ f i → i ∈ T) → s ≤ 65 := by
  intro f x y U T F V s hd hxy cap hT tx ty hC marked
  let C := (U x ∩ U y) ∩ F
  let S := C.biUnion fun i => f i \ {x, y}
  let B := V \ S
  have HC (i) (hi : i ∈ C) : {x, y} ⊆ f i ∧ (f i).card = 4 := by
    have hh : x ∈ f i ∧ y ∈ f i ∧ (f i).card = 4 := by simpa [C, U, F, and_assoc] using hi
    exact ⟨insert_subset hh.1 (singleton_subset_iff.mpr hh.2.1), hh.2.2⟩
  have cs : S.card = 8 := by
    have hh := Spacing.pair_count (f := f) hd C {x, y} (fun i hi => (HC i hi).1)
      (fun i hi => by simp [(HC i hi).2, hxy])
    change C.card = 4 at hC
    rw [hh, hC]
  have sv : S ⊆ V := by
    intro r hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
  have cv : V.card = 12 := by
    change (univ \ ({x, y} : Finset (Fin 14))).card = _
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [hxy]
  have cb : B.card = 4 := by rw [card_sdiff_of_subset sv, cs, cv]
  -- Either mark gives the same four leftover points.
  have leftover (z : Fin 14) (hz : z ∈ ({x, y} : Finset (Fin 14)))
      (tz : (U z ∩ T).card = 2) :
      (U z ∩ T).biUnion (fun i => f i \ {z}) = B := by
    have triple (i) (hi : i ∈ U z ∩ T) : {z} ⊆ f i ∧ (f i).card = 3 := by
      simpa [U, T] using hi
    have ht := Spacing.pair_count (f := f) hd (U z ∩ T) {z} (fun i h => (triple i h).1)
      (fun i h => by simp [(triple i h).2])
    refine eq_of_subset_of_card_le ?_ (by rw [ht, tz, cb])
    intro r hr
    obtain ⟨i, hi, hri⟩ := mem_biUnion.mp hr
    have avoid (j) (hj : j ∈ C) : r ∉ f j := by
      intro hrj
      have sub : {z} ⊆ f j := singleton_subset_iff.mpr ((HC j hj).1 hz)
      have he := Spacing.unique (f := f) hd (triple i hi).1 sub
        (by simp [(triple i hi).2]) hri hrj
      subst j
      have ha := (HC i hj).2
      have hb := (triple i hi).2
      omega
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < C.card by rw [show C.card = 4 from hC]; decide)
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => avoid k hk ((HC k hk).1 h)⟩, ?_⟩
    intro hrs
    obtain ⟨j, hj, hjr⟩ := mem_biUnion.mp hrs
    exact avoid j hj (mem_sdiff.mp hjr).1
  have bx := leftover x (by simp) tx
  have by' := leftover y (by simp) ty
  -- A row through either mark meeting B must be one of its two triples.
  have caught (z : Fin 14) (hz : (U z ∩ T).biUnion (fun i => f i \ {z}) = B)
      (i) (hi : z ∈ f i) (r) (hr : r ∈ B) (hri : r ∈ f i) : i ∈ T := by
    rw [← hz] at hr
    obtain ⟨j, hj, hrj⟩ := mem_biUnion.mp hr
    have hzt : {z} ⊆ f j ∧ (f j).card = 3 := by simpa [U, T] using hj
    have he := Spacing.unique (f := f) hd hzt.1 (singleton_subset_iff.mpr hi)
      (by simp [hzt.2]) hrj hri
    exact he ▸ (mem_inter.mp hj).2
  have cols (r) (hr : r ∈ B) : U r = T.filter (fun i => r ∈ f i) := by
    ext i
    constructor
    · intro hi
      have hr' := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨?_, hr'⟩
      by_cases hx : x ∈ f i
      · exact caught x bx i hx r hr hr'
      by_cases hy : y ∈ f i
      · exact caught y by' i hy r hr hr'
      exact marked i hx hy
    · exact fun hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  -- No triple meets B in more than two points.
  have rows (k) (hk : k ∈ T) : (f k ∩ B).card ≤ 2 := by
    by_cases hx : x ∈ f k
    · have hnot : x ∉ B := fun h =>
        (mem_sdiff.mp (mem_sdiff.mp h).1).2 (by simp)
      have sub : f k ∩ B ⊆ f k \ {x} := by
        intro r hr
        obtain ⟨h1, h2⟩ := mem_inter.mp hr
        exact mem_sdiff.mpr ⟨h1, fun h => hnot ((mem_singleton.mp h) ▸ h2)⟩
      apply le_trans (card_le_card sub)
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), card_singleton,
        show (f k).card = 3 from (mem_filter.mp hk).2]
    · have small (i) (hi : i ∈ U x ∩ T) : (f k ∩ f i).card ≤ 1 := by
        have hxt : x ∈ f i ∧ (f i).card = 3 := by simpa [U, T] using hi
        have h := hd i k (fun e => hx (e ▸ hxt.1))
        rw [card_sdiff, hxt.2] at h
        omega
      obtain ⟨a, b, _, hab⟩ := card_eq_two.mp tx
      have ha := small a (by simp [hab])
      have hb := small b (by simp [hab])
      have sub : f k ∩ B ⊆ (f k ∩ f a) ∪ (f k ∩ f b) := by
        intro r hr
        obtain ⟨hrk, hrb⟩ := mem_inter.mp hr
        rw [← bx, hab] at hrb
        obtain ⟨i, hi, hri⟩ := mem_biUnion.mp hrb
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_union_left _ (mem_inter.mpr ⟨hrk, (mem_sdiff.mp hri).1⟩)
        · obtain rfl := mem_singleton.mp hi
          exact mem_union_right _ (mem_inter.mpr ⟨hrk, (mem_sdiff.mp hri).1⟩)
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ha hb))
  have bsum : (∑ r ∈ B, (U r).card) ≤ 16 := by
    calc
      _ = ∑ r ∈ B, (T.filter fun i => r ∈ f i).card :=
        sum_congr rfl fun r h => congrArg card (cols r h)
      _ = ∑ i ∈ T, (f i ∩ B).card := Spacing.incidences f T B
      _ ≤ ∑ _i ∈ T, 2 := sum_le_sum rows
      _ ≤ 16 := by simp; omega
  have ssum : (∑ r ∈ S, (U r).card) ≤ 48 := by
    calc
      _ ≤ ∑ _r ∈ S, 6 := sum_le_sum fun r hr => cap r (sv hr)
      _ = 48 := by simp [cs]
  change (∑ r ∈ V, (U r).card) ≤ 65
  rw [← sum_sdiff sv]
  exact (Nat.add_le_add bsum ssum).trans (by decide)
