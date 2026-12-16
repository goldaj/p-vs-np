import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/- Number vertices from 0 to 2m-1. A forward step takes the successor,
   a backward step the predecessor. Only the path obtained by omitting
   the closing edge is needed. -/
namespace ChordCycle

def step (m : ℕ) (b : Bool) (a : ℕ) : ℕ :=
  if b then (if a+1 = 2*m then 0 else a+1)
  else (if a = 0 then 2*m-1 else a-1)

def offset (m : ℕ) (b : Bool) (a i : ℕ) : ℕ :=
  if b then (if a+i < 2*m then a+i else a+i-2*m)
  else (if i ≤ a then a-i else 2*m+a-i)

structure Along (m : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ i, i < 2*m → f i < 2*m
  adj : ∀ i, i+1 < 2*m →
    f (i+1) = step m true (f i) ∨ f (i+1) = step m false (f i)
  noReturn : ∀ i, i+2 < 2*m → f (i+2) ≠ f i

def direction (m : ℕ) (f : ℕ → ℕ) : Bool :=
  decide (f 1 = step m true (f 0))

variable {m : ℕ} {f : ℕ → ℕ}

theorem undo (b : Bool) {a : ℕ} (ha : a < 2*m) :
    step m (!b) (step m b a) = a := by
  cases b <;> simp [step] <;> split_ifs <;> omega

theorem steady (hf : Along m f) (i : ℕ) (hi : i+1 < 2*m) :
    f (i+1) = step m (direction m f) (f i) := by
  induction i with
  | zero =>
    unfold direction
    by_cases h : f 1 = step m true (f 0)
    · simp only [h, decide_true]
    · have h' := (hf.adj 0 hi).resolve_left h
      simpa [h] using h'
  | succ i ih =>
    have prev := ih (by omega)
    have back : step m (!(direction m f)) (f (i+1)) = f i := by
      rw [prev]
      exact undo _ (hf.bound i (by omega))
    have no : f (i+2) ≠ step m (!(direction m f)) (f (i+1)) := by
      rw [back]
      exact hf.noReturn i hi
    have choices := hf.adj (i+1) hi
    cases h : direction m f <;> rw [h] at no
    · exact choices.resolve_left no
    · exact choices.resolve_right no

theorem formula (hf : Along m f) (i : ℕ) (hi : i < 2*m) :
    f i = offset m (direction m f) (f 0) i := by
  have ha := hf.bound 0 (by omega)
  induction i with
  | zero => cases direction m f <;> simp [offset, ha]
  | succ i ih =>
    rw [steady hf i hi, ih (by omega)]
    cases direction m f <;> simp [step, offset] <;> split_ifs <;> omega

theorem antipodal (hm : 1 ≤ m) (hf : Along m f) :
    f m = if f 0 < m then f 0 + m else f 0 - m := by
  rw [formula hf m (by omega)]
  have ha := hf.bound 0 (by omega)
  cases direction m f <;> simp [offset] <;> split_ifs <;> omega

abbrev Word (m : ℕ) := Fin m → Bool

def bit (w : Word m) (i : ℕ) : Bool :=
  if h : i < m then w ⟨i,h⟩ else false

def charge (w : Word m) (i : ℕ) : Bool :=
  if i = 0 then !(bit w 0)
  else if i < m then bit w i else bit w (i-m)

def Preserves (w z : Word m) (f : ℕ → ℕ) : Prop :=
  ∀ i, i < 2*m → charge w i = charge z (f i)

theorem except_zero (hm : 1 ≤ m) (w : Word m) :
    charge w 0 ≠ charge w m := by
  have hm0 : m ≠ 0 := by omega
  simp [charge, hm0]

theorem ordinary (w : Word m) {i : ℕ} (hi : 0 < i) (hj : i < m) :
    charge w i = charge w (i+m) := by
  have h : ¬ i+m < m := by omega
  simp [charge, Nat.ne_of_gt hi, hj, h]

theorem two_origins (hm : 1 ≤ m) (hf : Along m f)
    {w z : Word m} (hp : Preserves w z f) : f 0 = 0 ∨ f 0 = m := by
  have diff : charge z (f 0) ≠ charge z (f m) := by
    rw [← hp 0 (by omega), ← hp m (by omega)]
    exact except_zero hm w
  rw [antipodal hm hf] at diff
  have bound := hf.bound 0 (by omega)
  by_cases a : f 0 < m
  · rw [ite_eq_left a] at diff
    left
    by_contra h
    exact diff (ordinary z (by omega) a)
  · rw [ite_eq_right a] at diff
    right
    by_contra h
    have eq := ordinary z (i := f 0 - m) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : m ≤ f 0)] at eq
    exact diff eq.symm

theorem read_second (w : Word m) (i : Fin m) :
    charge w (i.val+m) = w i := by
  have hi := i.isLt
  simp [charge, bit, show m ≠ 0 by omega, show ¬ i.val+m < m by omega, hi]

def code (m : ℕ) (f : ℕ → ℕ) : Bool × Bool :=
  (decide (f 0 = 0), direction m f)

theorem recovery (hm : 1 ≤ m) {g : ℕ → ℕ} (hf : Along m f) (hg : Along m g)
    {w w' z : Word m} (hp : Preserves w z f) (hq : Preserves w' z g)
    (key : code m f = code m g) : w = w' := by
  have first : f 0 = g 0 := by
    have same := congrArg Prod.fst key
    change decide (f 0 = 0) = decide (g 0 = 0) at same
    have ne : m ≠ 0 := by omega
    rcases two_origins hm hf hp with ha|ha <;>
      rcases two_origins hm hg hq with hb|hb <;> simp [ha,hb,ne] at same ⊢
  have dir : direction m f = direction m g := congrArg Prod.snd key
  funext i
  have hi := i.isLt
  have range : i.val+m < 2*m := by omega
  rw [← read_second w i, ← read_second w' i, hp _ range, hq _ range,
    formula hf _ range, formula hg _ range, first, dir]

/-- Every family of different words mapping into the same charged
    cycle injects into a two-bit code. -/
theorem four_bound (hm : 1 ≤ m) {k : ℕ} (z : Word m)
    (w : Fin k → Word m) (distinct : Function.Injective w)
    (maps : ∀ i, ∃ f, Along m f ∧ Preserves (w i) z f) : k ≤ 4 := by
  let F (i : Fin k) := Classical.choose (maps i)
  have he (i : Fin k) : Along m (F i) ∧ Preserves (w i) z (F i) := Classical.choose_spec (maps i)
  have encode : Function.Injective (fun i => code m (F i)) :=
    fun i j h => distinct (recovery hm (he i).1 (he j).1 (he i).2 (he j).2 h)
  simpa using Fintype.card_le_of_injective _ encode

end ChordCycle
