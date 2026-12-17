import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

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

/- Suppress the degree-two paths between successive open endpoints.
   Recenter the resulting Möbius ladder at a vertex labelled zero. -/
namespace Rungs

def near (r x y : ℕ) : Prop :=
  x + 1 = y ∨ y + 1 = x ∨ (x = 0 ∧ y + 1 = 2*r) ∨
  (y = 0 ∧ x + 1 = 2*r) ∨ x + r = y ∨ y + r = x

def corner (r x y : ℕ) : Prop :=
  ∃ w, 0 < w ∧ w < 2*r ∧ near r x w ∧ near r y w

/-- Among the three neighbours the chord is the unique one that
    spans a square with both other edges. No edge lengths are used. -/
theorem rung_iff (r : ℕ) (hr : 4 ≤ r) {x : ℕ} (hx : near r 0 x) :
    (∀ y : ℕ, near r 0 y → y ≠ x → corner r x y) ↔ x = r := by
  constructor
  · intro h
    by_contra ht
    have hc : x = 1 ∨ x + 1 = 2*r := by unfold near at hx; omega
    rcases hc with ha | ha
    · obtain ⟨w, hw, hw', h₁, h₂⟩ :=
        h (2*r-1) (by unfold near; omega) (by omega)
      unfold near at h₁ h₂
      omega
    · obtain ⟨w, hw, hw', h₁, h₂⟩ :=
        h 1 (by unfold near; omega) (by omega)
      unfold near at h₁ h₂
      omega
  · intro heq y hy hne
    subst r
    have hc : y = 1 ∨ y + 1 = 2*x := by unfold near at hy; omega
    rcases hc with ha | ha
    · exact ⟨x+1, by omega, by omega, by unfold near; omega, by unfold near; omega⟩
    · exact ⟨x-1, by omega, by omega, by unfold near; omega, by unfold near; omega⟩

end Rungs

namespace ChordCycle

variable {m r k : ℕ}

/- Z enumerates the completions at representatives of one chosen layer.
   P ranges over sets of original words, with arbitrary sharing. -/
def Maps (w z : Word m) : Prop := ∃ f, Along m f ∧ Preserves w z f

inductive Cover (Z : Fin k → Word r → Word m) : (Word m → Prop) → Prop
  | boundary {P} (i : Fin k) (inside : ∀ w, P w → ∃ t, Maps w (Z i t)) : Cover Z P
  | reuse {P Q} (transport : ∀ w, P w → Q w) (next : Cover Z Q) : Cover Z P
  | split {P Q R} (branch : ∀ w, P w → Q w ∨ R w)
      (left : Cover Z Q) (right : Cover Z R) : Cover Z P

theorem reaches {Z : Fin k → Word r → Word m} {P : Word m → Prop} (d : Cover Z P) :
    ∀ w, P w → ∃ a : Fin k × Word r, Maps w (Z a.1 a.2) := by
  induction d with
  | boundary i inside =>
    intro w hw
    obtain ⟨t, h⟩ := inside w hw
    exact ⟨(i,t), h⟩
  | reuse transport _ ih =>
    exact fun w hw => ih w (transport w hw)
  | split branch _ _ ih₁ ih₂ =>
    intro w hw
    exact (branch w hw).elim (ih₁ w) (ih₂ w)

/-- The hypothesis only needs inclusion under reuse. Two branches may
    overlap, and representatives may appear arbitrarily often. -/
theorem layer_bound (hm : 1 ≤ m) {Z : Fin k → Word r → Word m}
    (d : Cover Z (fun _ => True)) : 2^m ≤ k * 2^r * 4 := by
  have h (w : Word m) : ∃ a : Fin k × Word r, ∃ f, Along m f ∧
      Preserves w (Z a.1 a.2) f := reaches d w trivial
  choose a f hf hp using h
  let encode (w : Word m) := (a w, code m (f w))
  have inj : Function.Injective encode := by
    intro w w' he
    have same : a w = a w' := congrArg Prod.fst he
    have h' := hp w'
    rw [← same] at h'
    exact recovery hm (hf w) (hf w') (hp w) h' (congrArg Prod.snd he)
  simpa [Word, Fintype.card_fun] using Fintype.card_le_of_injective encode inj

def Layer (m i k : ℕ) : Prop :=
  ∃ Z : Fin k → Word (m-i) → Word m, Cover Z (fun _ => True)

theorem cost (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ m) (d : Layer m i k) : 2^i ≤ k * 4 := by
  obtain ⟨Z,h⟩ := d
  have key := layer_bound hm h
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2^(m-i) by exact Nat.pow_pos (by decide))
  rw [← Nat.pow_add, Nat.add_sub_of_le hi, Nat.mul_right_comm k 4]
  exact key

/-- p i counts whole-chord states with i chords fixed. h i counts
    intermediate states with i−1 fixed and one first port pinned. -/
def total (p h : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0
  | j+1 => total p h j + h (j+1) + p (j+1)

theorem aggregate (hm : 1 ≤ m) (p h : ℕ → ℕ) (j : ℕ) (hj : j ≤ m)
    (pre : ∀ i, i ≤ j → Layer m i (p i))
    (half : ∀ i, 1 ≤ i → i ≤ j → Layer m i (h i)) :
    4 * 2^j ≤ 4 * total p h j + 3 := by
  induction j with
  | zero =>
    have h₀ := cost hm (by omega) (pre 0 (by omega))
    simp only [total, Nat.pow_zero] at *
    omega
  | succ j ih =>
    have prior := ih (by omega) (fun i hi => pre i (by omega))
      (fun i hi hi' => half i hi (by omega))
    have h₁ := cost hm hj (pre _ le_rfl)
    have h₂ := cost hm hj (half _ (by omega) le_rfl)
    rw [total, Nat.pow_succ]
    rw [Nat.pow_succ] at h₁ h₂
    omega

/-- With the rim-exchange lemma one can take every layer. -/
theorem all_layers (hm : 5 ≤ m) (p h : ℕ → ℕ)
    (pre : ∀ i, i ≤ m → Layer m i (p i))
    (half : ∀ i, 1 ≤ i → i ≤ m → Layer m i (h i)) :
    2^m ≤ total p h m := by
  have main := aggregate (m := m) (by omega) p h m le_rfl pre half
  omega

end ChordCycle
