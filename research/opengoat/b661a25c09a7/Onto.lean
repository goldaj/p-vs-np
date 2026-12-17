import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/- A uniform signed core conditional on its vertices and internal
   clause indices is a surjection. These counts do not use a limit law. -/
namespace Onto
open Finset
noncomputable section
open scoped Classical
variable {m k : ℕ}

abbrev Words (m k : ℕ) := {w : Fin m → Fin k // Function.Surjective w}
def T (m k : ℕ) : ℕ := Fintype.card (Words m k)

/-- Prepending any letter preserves surjectivity. -/
def extend (x : Fin k × Words m k) : Words (m+1) k :=
  ⟨Fin.cases x.1 x.2.val, by
    intro a
    obtain ⟨j,h⟩ := x.2.property a
    exact ⟨j.succ,h⟩⟩

theorem lower (m k : ℕ) : k * T m k ≤ T (m+1) k := by
  have inj : Function.Injective (extend (m:=m) (k:=k)) := by
    intro x y he
    have eq := congrArg Subtype.val he
    apply Prod.ext
    · exact congrFun eq 0
    · apply Subtype.ext
      funext j
      exact congrFun eq j.succ
  simpa only [T, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

/-- Select one protected position for each letter. -/
def rep (w : Words (m+1) k) (a : Fin k) : Fin (m+1) :=
  Classical.choose (w.property a)

theorem read_rep (w : Words (m+1) k) (a : Fin k) : w.val (rep w a) = a :=
  Classical.choose_spec (w.property a)

def spare (w : Words (m+1) k) :=
  (univ : Finset (Fin (m+1))) \ univ.image (rep w)

theorem spare_card (w : Words (m+1) k) : (spare w).card = m+1-k := by
  have inj : Function.Injective (rep w) := by
    intro a b e
    simpa only [read_rep] using congrArg w.val e
  rw [spare, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ inj]
  simp

def indexSpare (w : Words (m+1) k) :
    Fin (m+1-k) ≃ {i // i ∈ spare w} :=
  Fintype.equivOfCardEq (by simp [spare_card])

/-- Swap the selected position to the front, then drop the front. -/
def sw (i j : Fin (m+1)) := if j = 0 then i else if j = i then 0 else j

theorem sw_zero (i : Fin (m+1)) : sw i 0 = i := by simp [sw]

theorem sw_twice (i j : Fin (m+1)) : sw i (sw i j) = j := by
  by_cases a : j = 0
  · subst j
    by_cases b : i = 0 <;> simp [sw,b]
  by_cases b : j = i
  · subst j
    simp [sw,a]
  simp [sw,a,b]

def shorten (w : Words (m+1) k) (i : Fin (m+1)) (h : i ∈ spare w) : Words m k :=
  ⟨fun j => w.val (sw i j.succ), by
    intro a
    have hn : sw i (rep w a) ≠ 0 := by
      intro e
      have eq := congrArg (sw i) e
      rw [sw_twice,sw_zero] at eq
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨a, mem_univ _, eq⟩)
    obtain ⟨j,hj⟩ : ∃ j : Fin m, j.succ = sw i (rep w a) := by
      generalize sw i (rep w a) = u at *
      cases u using Fin.cases with
      | zero => contradiction
      | succ j => exact ⟨j,rfl⟩
    refine ⟨j, ?_⟩
    change w.val (sw i j.succ) = a
    rw [hj,sw_twice]
    exact read_rep w a⟩

def encode (x : Words (m+1) k × Fin (m+1-k)) :
    Fin (m+1) × Fin k × Words m k :=
  let i := indexSpare x.1 x.2
  (i.val, x.1.val i.val, shorten x.1 i.val i.property)

def decode (y : Fin (m+1) × Fin k × Words m k) (j : Fin (m+1)) : Fin k :=
  (extend y.2).val (sw y.1 j)

theorem decode_encode (x : Words (m+1) k × Fin (m+1-k)) :
    decode (encode x) = x.1.val := by
  let i := indexSpare x.1 x.2
  have eq : ∀ j : Fin (m+1),
      (extend (encode x).2).val j = x.1.val (sw i.val j) := by
    intro j
    cases j using Fin.cases with
    | zero => rw [sw_zero]; rfl
    | succ j => rfl
  funext j
  change (extend (encode x).2).val (sw i.val j) = _
  rw [eq, sw_twice]

theorem encode_injective : Function.Injective (encode (m:=m) (k:=k)) := by
  rintro ⟨w,i⟩ ⟨v,j⟩ h
  have he := congrArg decode h
  rw [decode_encode,decode_encode] at he
  have eq : w = v := Subtype.ext he
  subst v
  have a : (indexSpare w i).val = (indexSpare w j).val := congrArg Prod.fst h
  have b := (indexSpare w).injective (Subtype.ext a)
  rw [b]

theorem upper (m k : ℕ) : (m+1-k) * T (m+1) k ≤ (m+1) * (k * T m k) := by
  have h := Fintype.card_le_of_injective _ (encode_injective (m:=m) (k:=k))
  rw [Nat.mul_comm (m+1-k)]
  simpa only [T, Fintype.card_prod, Fintype.card_fin] using h

/-- Range of the remaining alphabet and sample after exposure of all
    supplies and any prefix of successfully placed marked letters. -/
theorem ranges (n N B L t s j used : ℕ)
    (dense : 98*n ≤ 100*N) (subset : N ≤ n)
    (slots : 12*n ≤ B) (small : 20*L ≤ n) (loss : 10000*t ≤ n)
    (marks : j < t-s) (inside : used ≤ 2*L) :
    let u := 2*N-(t+s)-j-1
    let m' := B-L-used
    195*n ≤ 100*u ∧ u ≤ 2*n ∧ 1185*n ≤ 100*m' := by
  dsimp
  omega

end
end Onto
