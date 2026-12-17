import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- The cut of any initial segment of the D then seam order, r ≥ 4.
   Coordinates are zero-based. Both scans run forwards. -/
namespace BandRise
abbrev Cell := Int × Int

def Band (n r : Int) (p : Cell) : Prop :=
  0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
  p.2 < p.1 + r ∧ (p.1 ≤ p.2 ∨ n + p.2 < p.1 + r)

def D (n : Int) (p : Cell) : Prop :=
  0 < p.1 ∧ p.1 + 2 < n ∧ 1 < p.2 ∧ p.2 + 1 < n ∧ p.1 ≤ p.2

def rotated (b i k : Int) : Prop :=
  (b < i ∧ k ≤ b) ∨ (i < k ∧ (k ≤ b ∨ b < i))

/-- Sum then row in D. Cyclic row order after row 1 and cyclic
    column order after column n−3 in the complement. -/
def Before (n : Int) (p q : Cell) : Prop :=
  (D n p ∧ (¬ D n q ∨ p.1 + p.2 < q.1 + q.2 ∨
    (p.1 + p.2 = q.1 + q.2 ∧ p.1 < q.1))) ∨
  (¬ D n p ∧ ¬ D n q ∧ (rotated 1 p.1 q.1 ∨
    (p.1 = q.1 ∧ rotated (n-3) p.2 q.2)))

/-- Horizontal scan steps. The first constructor covers adjacent cells
    within either ordinary or wrap segments. -/
inductive Row (n r : Int) : Cell → Cell → Prop where
  | unit (i j : Int) (a : Band n r (i,j)) (b : Band n r (i,j+1)) :
      Row n r (i,j) (i,j+1)
  | gap (i : Int) (a : n-r < i) (b : i < n) :
      Row n r (i,i+r-1-n) (i,i)
  | join (i : Int) (a : 0 ≤ i) (b : i < n-r) :
      Row n r (i,i+r-1) (i+1,i+1)
  | wrap (i : Int) (a : n-r ≤ i) (b : i < n-1) :
      Row n r (i,n-1) (i+1,0)

inductive Col (n r : Int) : Cell → Cell → Prop where
  | unit (i j : Int) (a : Band n r (i,j)) (b : Band n r (i+1,j)) :
      Col n r (i,j) (i+1,j)
  | gap (j : Int) (a : 0 ≤ j) (b : j < r-1) :
      Col n r (j,j) (n-r+1+j,j)
  | wrap (j : Int) (a : 0 ≤ j) (b : j < r-1) :
      Col n r (n-1,j) (0,j+1)
  | join (j : Int) (a : r-1 ≤ j) (b : j < n-1) :
      Col n r (j,j) (j-r+2,j+1)

/-- Tail and head of a scan edge traversed against the schedule. -/
def RT (n r : Int) (p : Cell) : Prop :=
  (p.1 = 1 ∧ p.2 = 1) ∨
  (1 ≤ p.1 ∧ p.1 < n-r ∧ p.2 = p.1+r-1) ∨
  (n-r < p.1 ∧ n+p.2 = p.1+r-1)
def RH (p : Cell) : Prop :=
  (p.1 = 1 ∧ p.2 = 2) ∨ (2 ≤ p.1 ∧ p.1 = p.2)
def CT (n r : Int) (p : Cell) : Prop :=
  (p.1 = 0 ∧ p.2 ≠ 1) ∨
  (p.1 = p.2 ∧ (p.1 = 1 ∨ r-1 ≤ p.1) ∧ p.1 < n-1)
def CH (n r : Int) (p : Cell) : Prop :=
  (p.1 = 1 ∧ 2 ≤ p.2) ∨
  (1 ≤ p.1 ∧ p.1 ≤ n-r ∧ p.2 = p.1+r-1) ∨
  (n-r < p.1 ∧ n+p.2 = p.1+r-1 ∧ p.2 ≤ 1)

def Direction (n : Int) (T H : Cell → Prop) (p q : Cell) : Prop :=
  (Before n p q ∧ ¬ T p ∧ ¬ H q) ∨ (Before n q p ∧ T p ∧ H q)

variable {n r : Int} {p q : Cell}

theorem ordered (core : D n q → D n p ∧ p.1 + p.2 < q.1 + q.2)
    (seam : ¬ D n p → rotated 1 p.1 q.1 ∨ (p.1 = q.1 ∧ rotated (n-3) p.2 q.2)) :
    Before n p q := by
  by_cases a : D n p
  · by_cases b : D n q
    · exact Or.inl ⟨a, Or.inr (Or.inl (core b).2)⟩
    · exact Or.inl ⟨a, Or.inl b⟩
  · exact Or.inr ⟨a, fun b => a (core b).1, seam a⟩

set_option maxHeartbeats 800000 in
theorem row_direction (size : 2*r ≤ n) (wide : 4 ≤ r) (s : Row n r p q) :
    Direction n (RT n r) RH p q := by
  cases s with
  | unit i j a b =>
    by_cases h : i = 1 ∧ j = 1
    · right
      refine ⟨ordered ?_ ?_, ?_⟩
      all_goals simp only [Band, D, rotated, RT, RH, true_and] at *; omega
    · left
      refine ⟨ordered ?_ ?_, ?_⟩
      all_goals simp only [Band, D, rotated, RT, RH, true_and] at *; omega
  | gap => right; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, RT, RH, true_and, and_true] <;> omega
  | join i a b =>
    by_cases h : i = 0
    · left; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, RT, RH, and_true] <;> omega
    · right; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, RT, RH, and_true] <;> omega
  | wrap => left; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, RT, RH] <;> omega

set_option maxHeartbeats 800000 in
theorem col_direction (size : 2*r ≤ n) (wide : 4 ≤ r) (s : Col n r p q) :
    Direction n (CT n r) (CH n r) p q := by
  cases s with
  | unit i j a b =>
    by_cases h : i = 0 ∧ 2 ≤ j
    · right
      refine ⟨ordered ?_ ?_, ?_⟩
      all_goals simp only [Band, D, rotated, CT, CH] at *; omega
    · left
      refine ⟨ordered ?_ ?_, ?_⟩
      all_goals simp only [Band, D, rotated, CT, CH] at *; omega
  | gap j a b =>
    by_cases h : j ≤ 1
    · right; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, CT, CH, true_and] <;> omega
    · left; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, CT, CH, true_and] <;> omega
  | wrap => left; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, CT, CH] <;> omega
  | join => right; refine ⟨ordered ?_ ?_, ?_⟩ <;> simp only [D, rotated, CT, CH, true_and] <;> omega

open scoped Classical
noncomputable section

def flag (A : Prop) : Int := if A then 1 else 0
def Start (x : Cell) := x.1 = 0 ∧ x.2 = 0
def Stop (n : Int) (x : Cell) := x.1 = n-1 ∧ x.2 = n-1

/-- Incoming and outgoing incidence prices. A missing incidence costs zero. -/
def incoming (H : Cell → Prop) (x : Cell) : Int :=
  -1 + 2 * flag (H x) + flag (Start x)
def outgoing (n : Int) (T : Cell → Prop) (x : Cell) : Int :=
  1 - 2 * flag (T x) - flag (Stop n x)
def price (n : Int) (T H : Cell → Prop) (x : Cell) : Int :=
  incoming H x + outgoing n T x
def change (n r : Int) (x : Cell) : Int :=
  price n (RT n r) RH x + price n (CT n r) (CH n r) x

def Initial (n : Int) (P : Cell → Prop) : Prop :=
  ∀ x y, Before n x y → P y → P x
def pay (P : Cell → Prop) (x : Cell) (v : Int) := if P x then v else 0
def cut (P : Cell → Prop) (x y : Cell) : Int :=
  if P x then (if P y then 0 else 1) else (if P y then 1 else 0)

def Valid (n : Int) (T H : Cell → Prop) (x y : Cell) :=
  ¬ Stop n x ∧ ¬ Start y ∧ Direction n T H x y

theorem row_valid (size : 2*r ≤ n) (wide : 4 ≤ r) (s : Row n r p q) :
    Valid n (RT n r) RH p q := by
  refine ⟨?_, ?_, row_direction size wide s⟩ <;>
    cases s <;> simp only [Stop, Start, Band] at * <;> omega

theorem col_valid (size : 2*r ≤ n) (wide : 4 ≤ r) (s : Col n r p q) :
    Valid n (CT n r) (CH n r) p q := by
  refine ⟨?_, ?_, col_direction size wide s⟩ <;>
    cases s <;> simp only [Stop, Start, Band] at * <;> omega

variable {P T H : Cell → Prop} {A : Cell → Cell → Prop}

theorem one_edge (init : Initial n P) (d : Valid n T H p q) :
    cut P p q = pay P p (outgoing n T p) + pay P q (incoming H q) := by
  obtain ⟨l,r',e⟩ := d
  rcases e with ⟨f,s,t⟩ | ⟨f,s,t⟩
  · have h := init p q f
    by_cases u : P p
    · by_cases v : P q <;> simp [cut, pay, incoming, outgoing, flag, l, r', s, t, u, v]
    · have v : ¬ P q := fun c => u (h c)
      simp [cut, pay, u, v]
  · have h := init q p f
    by_cases v : P q
    · by_cases u : P p <;> simp [cut, pay, incoming, outgoing, flag, l, r', s, t, u, v]
    · have u : ¬ P p := fun c => v (h c)
      simp [cut, pay, u, v]

/-- A scan records the first vertex, its remaining list (including
    the last vertex), and the last vertex. -/
inductive Scan (E : Cell → Cell → Prop) : Cell → List Cell → Cell → Prop where
  | endAt (x) : Scan E x [] x
  | step {x y z xs} (e : E x y) (tail : Scan E y xs z) :
      Scan E x (y :: xs) z

def cost (P : Cell → Prop) (p : Cell) : List Cell → Int
  | [] => 0
  | q :: qs => cut P p q + cost P q qs

theorem scan_sum {x z : Cell} {xs : List Cell} (s : Scan A x xs z)
    (init : Initial n P) (edges : ∀ {a b}, A a b → Valid n T H a b) :
    cost P x xs + pay P x (incoming H x) + pay P z (outgoing n T z) =
      ((x :: xs).map fun v => pay P v (price n T H v)).sum := by
  induction s with
  | endAt x =>
    by_cases f : P x <;> simp [cost, pay, price, f]
  | @step x y z xs e _ ih =>
    have w := one_edge init (edges e)
    have h : pay P x (price n T H x) =
        pay P x (incoming H x) + pay P x (outgoing n T x) := by
      by_cases f : P x <;> simp [pay, price, f]
    rw [cost, List.map_cons, List.sum_cons, h]
    omega

def First (p : Cell) := p.1 = 1 ∧ p.2 = 2
def F (p : Cell) := p.1 = 1 ∧ p.2 = 1
def B (n r : Int) (p : Cell) := p.1 = n-r ∧ p.2 = n-1
def Along (r : Int) (p : Cell) := p.1 = 1 ∧ 2 ≤ p.2 ∧ p.2 < r
def Diag (r : Int) (p : Cell) := p.1 = p.2 ∧ 2 ≤ p.1 ∧ p.1 ≤ r-2
def Top (p : Cell) := p.1 = 0 ∧ 2 ≤ p.2
def Side (n r : Int) (p : Cell) := n-r < p.1 ∧ 2 ≤ p.2 ∧ n+p.2 = p.1+r-1

theorem separate {U V W : Prop} (e : U ↔ V ∨ W) (d : V → ¬ W) :
    flag U = flag V + flag W := by
  by_cases v : V
  · have u := e.mpr (Or.inl v)
    simp [flag, u, v, d v]
  · have uw : U ↔ W := by simp [e, v]
    simp [flag, v, uw]

def LongDiag (n r : Int) (p : Cell) :=
  p.1 = p.2 ∧ r-1 ≤ p.1 ∧ p.1 < n-1

theorem diagonals (size : 2*r ≤ n) (wide : 4 ≤ r) (cell : Band n r p) :
    flag (RH p) - flag (CT n r p) + flag (Start p) - flag (Stop n p) =
    flag (First p) + flag (Diag r p) - flag (Top p) - flag (F p) := by
  have a : flag (RH p) = flag (First p) + flag (Diag r p) +
      (flag (LongDiag n r p) + flag (Stop n p)) := by
    have e : flag (RH p) = flag (First p ∨ Diag r p) +
        flag (LongDiag n r p ∨ Stop n p) := by
      apply separate <;> simp only [Band, RH, First, Diag, LongDiag, Stop] at * <;> omega
    rw [e, separate (V := First p) (W := Diag r p) Iff.rfl (by unfold First Diag; omega),
      separate (V := LongDiag n r p) (W := Stop n p) Iff.rfl (by unfold LongDiag Stop; omega)]
  have b : flag (CT n r p) = flag (Start p) + flag (Top p) +
      (flag (F p) + flag (LongDiag n r p)) := by
    have e : flag (CT n r p) = flag (Start p ∨ Top p) + flag (F p ∨ LongDiag n r p) := by
      apply separate <;> simp only [Band, CT, Start, Top, F, LongDiag] at * <;> omega
    rw [e, separate (V := Start p) (W := Top p) Iff.rfl (by unfold Start Top; omega),
      separate (V := F p) (W := LongDiag n r p) Iff.rfl (by unfold LongDiag F; omega)]
  omega

def Common (n r : Int) (p : Cell) :=
  (1 ≤ p.1 ∧ p.1 < n-r ∧ p.2 = p.1+r-1) ∨
  (n-r < p.1 ∧ n+p.2 = p.1+r-1 ∧ p.2 ≤ 1)

theorem boundaries (size : 2*r ≤ n) (wide : 4 ≤ r) (cell : Band n r p) :
    flag (CH n r p) - flag (RT n r p) =
    flag (Along r p) + flag (B n r p) - flag (F p) - flag (Side n r p) := by
  have a : flag (CH n r p) =
      flag (Along r p ∨ B n r p) + flag (Common n r p) := by
    apply separate <;> simp only [Band, CH, Along, B, Common] at * <;> omega
  have b : flag (RT n r p) =
      flag (F p ∨ Side n r p) + flag (Common n r p) := by
    apply separate <;> simp only [Band, RT, F, Side, Common] at * <;> omega
  rw [a, b, separate (V := Along r p) (W := B n r p) Iff.rfl (by unfold Along B; omega),
    separate (V := F p) (W := Side n r p) Iff.rfl (by unfold F Side; omega)]
  omega

/-- All increases and decreases, with a doubled rise at (1,2) and a doubled fall at (1,1). -/
theorem signed_change (size : 2*r ≤ n) (wide : 4 ≤ r) (cell : Band n r p) :
    change n r p =
    2 * (flag (Along r p) + flag (First p) + flag (Diag r p) + flag (B n r p) -
      flag (Top p) - flag (Side n r p) - 2*flag (F p)) := by
  have one := diagonals size wide cell
  have two := boundaries size wide cell
  unfold change price incoming outgoing
  omega

open Finset

abbrev start : Cell := (0,0)
def last (n : Int) : Cell := (n-1,n-1)

/-- The two paths are summed separately. This preserves edge multiplicity. -/
theorem prefix_cost {xs ys : List Cell} (size : 2*r ≤ n) (wide : 4 ≤ r)
    (rows : Scan (Row n r) start xs (last n))
    (cols : Scan (Col n r) start ys (last n))
    (perm : xs.Perm ys) (unique : (start :: xs).Nodup)
    (init : Initial n P) :
    cost P start xs + cost P start ys =
      ∑ v ∈ (start :: xs).toFinset, pay P v (change n r v) := by
  have a := scan_sum rows init (row_valid size wide)
  have b := scan_sum cols init (col_valid size wide)
  have ar : incoming RH start = 0 := by
    simp [incoming, flag, RH, Start]
  have br : outgoing n (RT n r) (last n) = 0 := by
    have h : ¬ RT n r (last n) := by unfold RT last; dsimp; omega
    have k : Stop n (last n) := ⟨rfl, rfl⟩
    simp [outgoing, flag, h, k]
  have ac : incoming (CH n r) start = 0 := by
    have h : ¬ CH n r start := by unfold CH start; dsimp; omega
    simp [incoming, flag, h, Start, start]
  have bc : outgoing n (CT n r) (last n) = 0 := by
    have h : ¬ CT n r (last n) := by unfold CT last; dsimp; omega
    have k : Stop n (last n) := ⟨rfl, rfl⟩
    simp [outgoing, flag, h, k]
  have zero : ∀ v, pay P v 0 = 0 := fun v => by simp [pay]
  rw [ar, br, zero, zero, add_zero, add_zero] at a
  rw [ac, bc, zero, zero, add_zero, add_zero] at b
  let f := fun v => pay P v (price n (RT n r) RH v)
  let g := fun v => pay P v (price n (CT n r) (CH n r) v)
  have same := ((perm.cons start).map g).sum_eq
  change cost P start ys = ((start :: ys).map g).sum at b
  rw [← same] at b
  change cost P start xs = ((start :: xs).map f).sum at a
  rw [a, b, ← List.sum_toFinset f unique, ← List.sum_toFinset g unique,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : P v <;> simp [pay, change, h]

theorem budget (S : Finset Cell) (E : Cell → Prop) (k : Int)
    (index : Cell → Int) (pos : 0 ≤ k)
    (within : ∀ p, E p → 0 ≤ index p ∧ index p < k)
    (unique : ∀ p q, E p → E q → index p = index q → p = q) :
    (∑ p ∈ S, flag (E p)) ≤ k := by
  have bound : (S.filter E).card ≤ (range k.toNat).card := by
    apply card_le_card_of_injOn (fun p => (index p).toNat)
    · intro p hp
      have h := within p (mem_filter.mp hp).2
      change (index p).toNat ∈ range k.toNat
      exact mem_range.mpr (by omega)
    · intro p hp q hq h
      have a := (mem_filter.mp hp).2
      have b := (mem_filter.mp hq).2
      have ha := within p a
      have hb := within q b
      exact unique p q a b (by dsimp at h; omega)
  rw [card_range] at bound
  unfold flag
  rw [← sum_filter, sum_const]
  simp only [nsmul_eq_mul, mul_one]
  exact le_trans (Int.ofNat_le.mpr bound) (le_of_eq (Int.toNat_of_nonneg pos))

theorem flag_nonneg (X : Prop) : 0 ≤ flag X := by
  unfold flag
  split <;> decide

theorem charges (size : 2*r ≤ n) (wide : 4 ≤ r) (S : Finset Cell)
    (cells : ∀ p ∈ S, Band n r p) (P : Cell → Prop) :
    (∑ p ∈ S, pay P p (change n r p)) ≤ 4*r-8 + 2 * flag (P (n-r,n-1)) := by
  have a := budget S (Along r) (r-2) (fun p => p.2 - 2) (by omega)
    (by intro p h; unfold Along at h; omega)
    (by intro p q hp hq h; unfold Along at hp hq; apply Prod.ext <;> omega)
  have f := budget S First 1 (fun _ => 0) (by omega)
    (by intro p _; omega)
    (by intro p q hp hq _; unfold First at hp hq; apply Prod.ext <;> omega)
  have d := budget S (Diag r) (r-3) (fun p => p.1 - 2) (by omega)
    (by intro p h; unfold Diag at h; omega)
    (by intro p q hp hq h; unfold Diag at hp hq; apply Prod.ext <;> omega)
  have b := budget S (fun p => B n r p ∧ P p) (flag (P (n-r,n-1))) (fun _ => 0)
    (flag_nonneg _)
    (by
      intro p h
      have ep : p = (n-r,n-1) := Prod.ext h.1.1 h.1.2
      have g : P (n-r,n-1) := ep ▸ h.2
      simp [flag, g])
    (by intro p q hp hq _; unfold B at hp hq; apply Prod.ext <;> omega)
  let weight (p : Cell) :=
    flag (Along r p) + flag (First p) + flag (Diag r p) + flag (B n r p ∧ P p)
  have cap : (∑ p ∈ S, weight p) ≤ 2*r-4 + flag (P (n-r,n-1)) := by
    unfold weight
    simp only [sum_add_distrib]
    omega
  have bound : (∑ p ∈ S, pay P p (change n r p)) ≤
      ∑ p ∈ S, (weight p + weight p) := by
    apply sum_le_sum
    intro p hp
    unfold pay weight
    split
    next hi =>
      rw [signed_change size wide (cells p hp)]
      have eq : flag (B n r p ∧ P p) = flag (B n r p) := by simp [hi]
      rw [eq]
      have t := flag_nonneg (Top p)
      have s := flag_nonneg (Side n r p)
      have u := flag_nonneg (F p)
      omega
    next =>
      have u := flag_nonneg (Along r p)
      have v := flag_nonneg (First p)
      have w := flag_nonneg (Diag r p)
      have z := flag_nonneg (B n r p ∧ P p)
      omega
  rw [sum_add_distrib] at bound
  omega

/-- At every prefix the two-scan cost is at most 4r−8, with a possible
    extra two precisely from including the first seam vertex. -/
theorem scan_bound {xs ys : List Cell} (size : 2*r ≤ n) (wide : 4 ≤ r)
    (rows : Scan (Row n r) start xs (last n))
    (cols : Scan (Col n r) start ys (last n))
    (perm : xs.Perm ys) (unique : (start :: xs).Nodup)
    (cells : ∀ p ∈ start :: xs, Band n r p)
    (init : Initial n P) :
    cost P start xs + cost P start ys ≤ 4*r-8 + 2 * flag (P (n-r,n-1)) := by
  rw [prefix_cost size wide rows cols perm unique init]
  apply charges size wide
  intro p h
  exact cells p (List.mem_toFinset.mp h)

/-- No seam entry can precede (n−r,n−1). -/
theorem first_seam (size : 2*r ≤ n) (wide : 4 ≤ r) (cell : Band n r p)
    (out : ¬ D n p) (other : ¬ B n r p) :
    Before n (n-r,n-1) p := by
  right
  refine ⟨?_, out, ?_⟩ <;> simp only [Band, D, B, rotated] at * <;> omega

theorem jump (size : 2*r ≤ n) (wide : 4 ≤ r) :
    change n r (n-r,n-1) = 2 := by
  rw [signed_change size wide (by simp only [Band]; omega)]
  have along : ¬ Along r (n-r,n-1) := by unfold Along; dsimp; omega
  have first : ¬ First (n-r,n-1) := by unfold First; dsimp; omega
  have diag : ¬ Diag r (n-r,n-1) := by unfold Diag; dsimp; omega
  have b : B n r (n-r,n-1) := ⟨rfl, rfl⟩
  have top : ¬ Top (n-r,n-1) := by unfold Top; dsimp; omega
  have side : ¬ Side n r (n-r,n-1) := by unfold Side; dsimp; omega
  have f : ¬ F (n-r,n-1) := by unfold F; dsimp; omega
  simp [flag, along, first, diag, b, top, side, f]

theorem later (size : 2*r ≤ n) (wide : 4 ≤ r) (cell : Band n r p)
    (out : ¬ D n p) (other : ¬ B n r p) : change n r p ≤ 0 := by
  rw [signed_change size wide cell]
  have along : ¬ Along r p := by unfold Along; unfold D at out; omega
  have first : ¬ First p := by unfold First; unfold D at out; omega
  have diag : ¬ Diag r p := by unfold Diag; unfold D at out; omega
  have h : flag (Along r p) + flag (First p) + flag (Diag r p) + flag (B n r p) = 0 := by
    simp [flag, along, first, diag, other]
  have t := flag_nonneg (Top p)
  have s := flag_nonneg (Side n r p)
  have u := flag_nonneg (F p)
  omega

/- The literal sorted band lists satisfy the scan hypotheses. -/
def grid (n r : Int) : Finset Cell :=
  (((range n.toNat) ×ˢ (range n.toNat)).image
    (fun p => ((p.1 : Int), (p.2 : Int)))).filter (Band n r)

theorem mem_grid (x : Cell) : x ∈ grid n r ↔ Band n r x := by
  rw [grid, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply mem_image.mpr
  refine ⟨(x.1.toNat, x.2.toNat), ?_, ?_⟩
  · simp only [mem_product, mem_range]
    unfold Band at h
    omega
  · apply Prod.ext <;> dsimp <;> unfold Band at h <;> omega

def RL (p q : Cell) := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
def CL (p q : Cell) := p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)

instance : IsTrans Cell RL := ⟨by intro a b c; unfold RL; omega⟩
instance : Std.Total RL := ⟨by intro a b; unfold RL; omega⟩
instance : Std.Antisymm RL := ⟨by
  intro a b h k; unfold RL at h k; apply Prod.ext <;> omega⟩
instance : IsTrans Cell CL := ⟨by intro a b c; unfold CL; omega⟩
instance : Std.Total CL := ⟨by intro a b; unfold CL; omega⟩
instance : Std.Antisymm CL := ⟨by
  intro a b h k; unfold CL at h k; apply Prod.ext <;> omega⟩

def Adj (n r : Int) (R : Cell → Cell → Prop) (x y : Cell) :=
  Band n r x ∧ Band n r y ∧ R x y ∧ x ≠ y ∧
  ∀ z, Band n r z → R x z → R z y → z = x ∨ z = y

theorem row_adj (size : 2*r ≤ n) (wide : 4 ≤ r) (s : Adj n r RL p q) :
    Row n r p q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  obtain ⟨a,b,c,d,empty⟩ := s
  simp only [Band, RL, ne_eq, Prod.mk.injEq] at a b c d
  have between (x y : Int) (hx : Band n r (x,y))
      (lo : RL (i,j) (x,y)) (hi : RL (x,y) (k,l)) :
      (x = i ∧ y = j) ∨ (x = k ∧ y = l) := by
    simpa only [Prod.mk.injEq] using empty (x,y) hx lo hi
  by_cases same : i = k
  · subst k
    by_cases next : l = j+1
    · subst l; exact Row.unit i j a b
    have gap : j = i+r-1-n := by
      by_cases endLow : j = i+r-1-n
      · exact endLow
      have h := between i (j+1) (by simp only [Band]; omega)
        (by simp only [RL, true_and]; omega) (by simp only [RL, true_and]; omega)
      omega
    have h := between i i (by simp only [Band]; omega)
      (by simp only [RL, true_and]; omega) (by simp only [RL, true_and]; omega)
    have el : l = i := by omega
    subst l
    subst j
    exact Row.gap i (by omega) (by omega)
  by_cases low : i < n-r
  · have h := between i (i+r-1) (by simp only [Band]; omega)
      (by simp only [RL, true_and]; omega) (by simp only [RL]; omega)
    have t := between (i+1) (i+1) (by simp only [Band]; omega)
      (by simp only [RL]; omega) (by simp only [RL]; omega)
    have ej : j = i+r-1 := by omega
    have ek : k = i+1 := by omega
    have el : l = i+1 := by omega
    subst j; subst k; subst l
    exact Row.join i (by omega) low
  · have h := between i (n-1) (by simp only [Band]; omega)
      (by simp only [RL, true_and]; omega) (by simp only [RL]; omega)
    have t := between (i+1) 0 (by simp only [Band]; omega)
      (by simp only [RL]; omega) (by simp only [RL]; omega)
    have ej : j = n-1 := by omega
    have ek : k = i+1 := by omega
    have el : l = 0 := by omega
    subst j; subst k; subst l
    exact Row.wrap i (by omega) (by omega)

def mirror (n : Int) (x : Cell) : Cell := (n-1-x.2,n-1-x.1)

theorem mirror_twice (x : Cell) : mirror n (mirror n x) = x := by
  apply Prod.ext <;> simp only [mirror] <;> omega

theorem mirror_band (h : Band n r p) : Band n r (mirror n p) := by
  simp only [mirror, Band] at *
  omega

theorem mirror_order (h : CL p q) : RL (mirror n q) (mirror n p) := by
  simp only [mirror, RL, CL] at *
  omega

theorem flip_order (h : RL p q) : CL (mirror n q) (mirror n p) := by
  simp only [mirror, RL, CL] at *
  omega

theorem mirror_row (h : Row n r p q) : Col n r (mirror n q) (mirror n p) := by
  cases h with
  | unit i j a b =>
    have u := mirror_band a
    have v := mirror_band b
    have e : n-1-j = n-1-(j+1)+1 := by omega
    simp only [mirror] at u v ⊢
    rw [e] at u ⊢
    exact Col.unit _ _ v u
  | gap i a b =>
    simp only [mirror]
    rw [show n-1-(i+r-1-n) = n-r+1+(n-1-i) by omega]
    exact Col.gap _ (by omega) (by omega)
  | join i a b =>
    simp only [mirror]
    rw [show n-1-(i+r-1) = n-1-(i+1)-r+2 by omega,
        show n-1-i = n-1-(i+1)+1 by omega]
    exact Col.join _ (by omega) (by omega)
  | wrap i a b =>
    simp only [mirror, sub_zero, sub_self]
    rw [show n-1-i = n-1-(i+1)+1 by omega]
    exact Col.wrap _ (by omega) (by omega)

theorem col_adj (size : 2*r ≤ n) (wide : 4 ≤ r) (s : Adj n r CL p q) :
    Col n r p q := by
  obtain ⟨a,b,c,d,empty⟩ := s
  have h : Adj n r RL (mirror n q) (mirror n p) := by
    refine ⟨mirror_band b, mirror_band a, mirror_order c, ?_, ?_⟩
    · intro e; apply d
      simpa only [mirror_twice] using congrArg (mirror n) e.symm
    · intro z m lo hi
      have f := flip_order (n := n) hi
      have g := flip_order (n := n) lo
      rw [mirror_twice] at f g
      rcases empty _ (mirror_band m) f g with e|e
      · right; simpa only [mirror_twice] using congrArg (mirror n) e
      · left; simpa only [mirror_twice] using congrArg (mirror n) e
  simpa only [mirror_twice] using mirror_row (row_adj size wide h)

theorem build_scan {R E : Cell → Cell → Prop} [IsTrans Cell R] [Std.Antisymm R]
    (step : ∀ {p q}, Adj n r R p q → E p q)
    (last_mem : Band n r (last n)) (high : ∀ p, Band n r p → R p (last n))
    {l : List Cell} (order : (p :: l).Pairwise R) (nd : (p :: l).Nodup)
    (inc : ∀ x ∈ p :: l, Band n r x)
    (all : ∀ x, Band n r x → R p x → x ∈ p :: l) :
    Scan E p l (last n) := by
  induction l generalizing p with
  | nil =>
    have h := all _ last_mem (high p (inc p (by simp)))
    have e : last n = p := by simpa using h
    subst p
    exact Scan.endAt _
  | cons q l ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨np,nd'⟩ := List.nodup_cons.mp nd
    have pq : R p q := le q (by simp)
    have ne : p ≠ q := by intro e; exact np (by simp [e])
    have rest : ∀ x, Band n r x → R q x → x ∈ q :: l := by
      intro x hx qx
      rcases List.mem_cons.mp (all x hx (IsTrans.trans _ _ _ pq qx)) with e|m
      · subst x
        exact False.elim (ne (Std.Antisymm.antisymm _ _ pq qx))
      · exact m
    refine Scan.step (step ⟨inc _ (by simp), inc _ (by simp), pq, ne, ?_⟩)
      (ih tail nd' (fun x hx => inc x (List.mem_cons_of_mem _ hx)) rest)
    intro z hz lo hi
    rcases List.mem_cons.mp (all z hz lo) with e|m
    · exact Or.inl e
    rcases List.mem_cons.mp m with e|m
    · exact Or.inr e
    · exact Or.inr (Std.Antisymm.antisymm _ _ hi ((List.pairwise_cons.mp tail).1 z m))

theorem sorted_scan (R : Cell → Cell → Prop) [DecidableRel R]
    [IsTrans Cell R] [Std.Antisymm R] [Std.Total R]
    {E : Cell → Cell → Prop}
    (size : 2*r ≤ n) (wide : 4 ≤ r)
    (step : ∀ {p q}, Adj n r R p q → E p q)
    (low : ∀ p, Band n r p → R start p) (high : ∀ p, Band n r p → R p (last n)) :
    ∃ xs, (grid n r).sort R = start :: xs ∧ Scan E start xs (last n) := by
  have a : Band n r start := by simp only [Band]; omega
  have b : Band n r (last n) := by simp only [Band, last]; omega
  have o := pairwise_sort (grid n r) R
  have u := sort_nodup (grid n r) R
  have m : ∀ p, p ∈ (grid n r).sort R ↔ Band n r p :=
    fun p => (mem_sort R).trans (mem_grid p)
  cases e : (grid n r).sort R with
  | nil =>
    have v := (m start).mpr a
    simp [e] at v
  | cons p xs =>
    rw [e] at o u
    simp only [e] at m
    have h : p = start := by
      rcases List.mem_cons.mp ((m start).mpr a) with t|t
      · exact t.symm
      · exact Std.Antisymm.antisymm _ _ ((List.pairwise_cons.mp o).1 _ t)
          (low _ ((m p).mp (by simp)))
    subst p
    exact ⟨xs, rfl, build_scan step b high o u
      (fun p h => (m p).mp h) (fun p h _ => (m p).mpr h)⟩

/- Verify the actual schedule order, including its tie convention. -/
def EarlierEq (n : Int) (p q : Cell) := p = q ∨ Before n p q

theorem before_core (h : Before n p q) (hq : D n q) : D n p := by
  rcases h with a|a
  · exact a.1
  · exact False.elim (a.2.1 hq)

theorem before_trans {z : Cell} (a : Before n p q) (b : Before n q z) :
    Before n p z := by
  by_cases hp : D n p
  · by_cases hz : D n z
    · have hq := before_core b hz
      simp only [Before, hp, hq, hz, not_true_eq_false, true_and, false_and,
        or_false, false_or] at a b ⊢
      omega
    · exact Or.inl ⟨hp, Or.inl hz⟩
  · have hq : ¬ D n q := fun c => hp (before_core a c)
    have hz : ¬ D n z := fun c => hq (before_core b c)
    simp [Before, hp, hq, hz, rotated] at a b ⊢
    omega

theorem anti (a : Before n p q) (b : Before n q p) : False := by
  have bad := before_trans a b
  simp [Before, rotated] at bad
  omega

instance : IsTrans Cell (EarlierEq n) := ⟨by
  intro a b c ab bc
  rcases ab with rfl|ab
  · exact bc
  rcases bc with rfl|bc
  · exact Or.inr ab
  exact Or.inr (before_trans ab bc)⟩

instance : Std.Antisymm (EarlierEq n) := ⟨by
  intro a b ab ba
  rcases ab with h|h
  · exact h
  rcases ba with k|k
  · exact k.symm
  exact False.elim (anti h k)⟩

instance : Std.Total (EarlierEq n) := ⟨by
  intro p q
  by_cases hp : D n p <;> by_cases hq : D n q
  · by_cases e : p.1 = q.1 ∧ p.2 = q.2
    · exact Or.inl (Or.inl (Prod.ext e.1 e.2))
    simp [EarlierEq, Before, hp, hq]
    omega
  · exact Or.inl (Or.inr (Or.inl ⟨hp, Or.inl hq⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hq, Or.inl hp⟩))
  · by_cases e : p.1 = q.1 ∧ p.2 = q.2
    · exact Or.inl (Or.inl (Prod.ext e.1 e.2))
    simp [EarlierEq, Before, hp, hq, rotated]
    omega⟩

def schedule (n r : Int) := (grid n r).sort (EarlierEq n)

def chosen (n r : Int) (k : Nat) (p : Cell) := p ∈ (schedule n r).take k

def ideal (n r : Int) (k : Nat) (p : Cell) :=
  ∃ q, chosen n r k q ∧ EarlierEq n p q

theorem initial_prefix (k : Nat) : Initial n (ideal n r k) := by
  intro x y lt h
  obtain ⟨z,hz,le⟩ := h
  exact ⟨z,hz,IsTrans.trans x y z (show EarlierEq n x y from Or.inr lt) le⟩

theorem ideal_iff (k : Nat) (h : Band n r p) :
    ideal n r k p ↔ chosen n r k p := by
  refine ⟨?_, fun hp => ⟨p,hp,Or.inl rfl⟩⟩
  rintro ⟨q,hq,pq⟩
  have full : p ∈ schedule n r := (mem_sort _).mpr ((mem_grid p).mpr h)
  have so : (schedule n r).Pairwise (EarlierEq n) := pairwise_sort _ _
  rw [← List.take_append_drop k (schedule n r)] at full so
  rcases List.mem_append.mp full with hp|hp
  · exact hp
  · have qp := so.rel_of_mem_append hq hp
    have e : p = q := Std.Antisymm.antisymm _ _ pq qp
    exact e.symm ▸ hq

def line (P : Cell → Prop) : List Cell → Int
  | [] => 0
  | p :: xs => cost P p xs

theorem same_cost {xs : List Cell} (k : Nat)
    (cells : ∀ v ∈ p :: xs, Band n r v) :
    cost (chosen n r k) p xs = cost (ideal n r k) p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons q xs ih =>
    rw [cost, cost, ih (fun v hv => cells v (List.mem_cons_of_mem _ hv))]
    have a := ideal_iff k (cells p (by simp))
    have b := ideal_iff k (cells q (by simp))
    simp only [cut, a, b]

/-- Every natural prefix length, on the two actual lexicographic scans. -/
theorem literal_bound (size : 2*r ≤ n) (wide : 4 ≤ r) (k : Nat) :
    line (chosen n r k) ((grid n r).sort RL) +
    line (chosen n r k) ((grid n r).sort CL) ≤
      4*r-8 + 2 * flag (chosen n r k (n-r,n-1)) := by
  obtain ⟨xs, er, hr⟩ := sorted_scan RL size wide (row_adj size wide)
    (by intro x h; unfold Band at h; simp only [RL]; omega)
    (by intro x h; unfold Band at h; simp only [RL, last]; omega)
  obtain ⟨ys, ec, hc⟩ := sorted_scan CL size wide (col_adj size wide)
    (by intro x h; unfold Band at h; simp only [CL]; omega)
    (by intro x h; unfold Band at h; simp only [CL, last]; omega)
  have pr := (sort_perm_toList (grid n r) RL).trans (sort_perm_toList (grid n r) CL).symm
  have nd := sort_nodup (grid n r) RL
  rw [er,ec] at pr
  rw [er] at nd
  have a : ∀ p ∈ start :: xs, Band n r p := by
    intro p hp
    rw [← er] at hp
    exact (mem_grid p).mp ((mem_sort RL).mp hp)
  have b : ∀ p ∈ start :: ys, Band n r p := by
    intro p hp
    rw [← ec] at hp
    exact (mem_grid p).mp ((mem_sort CL).mp hp)
  have j : Band n r (n-r,n-1) := by simp only [Band]; omega
  rw [er, ec, line, line, same_cost k a, same_cost k b,
    ← propext (ideal_iff k j)]
  exact scan_bound size wide hr hc pr.cons_inv nd a (initial_prefix k)

theorem upper (size : 2*r ≤ n) (wide : 4 ≤ r) (k : Nat) :
    line (chosen n r k) ((grid n r).sort RL) +
    line (chosen n r k) ((grid n r).sort CL) ≤ 4*r-6 := by
  have h := literal_bound size wide k
  unfold flag at h
  split at h <;> omega


end
end BandRise

namespace LiteralBand
open Finset
open BandRise
noncomputable section
open scoped Classical

variable {n r : ℤ}

def cells (n r : ℤ) : Finset Cell :=
  let J := Finset.range n.toNat
  ((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))

def rows (n r : ℤ) := (cells n r).toList.mergeSort
  (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
def cols (n r : ℤ) := (cells n r).toList.mergeSort
  (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))

def amount (S T : List Cell) :=
  ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum

theorem cells_eq (n r : ℤ) : cells n r = grid n r := by
  ext p
  simp only [cells, grid, Band, mem_filter]
  rfl

theorem sorted_eq (s : Finset Cell) (R : Cell → Cell → Prop)
    [DecidableRel R] [Std.Total R] [IsTrans Cell R] [Std.Antisymm R]
    (le : Cell → Cell → Bool) (spec : ∀ a b, le a b = true ↔ R a b) :
    s.toList.mergeSort le = s.sort R := by
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c h j
    exact (spec a c).mpr (IsTrans.trans a b c ((spec a b).mp h) ((spec b c).mp j))
  have tot : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simpa only [Bool.or_eq_true, spec] using (Std.Total.total (r:=R) a b)
  have so := List.pairwise_mergeSort tr tot s.toList
  apply List.Perm.eq_of_pairwise' (List.Pairwise.imp (fun {a b} h =>
    (spec a b).mp h) so) (pairwise_sort s R)
  exact (List.mergeSort_perm _ _).trans (sort_perm_toList s R).symm

theorem rows_eq (n r : ℤ) : rows n r = (grid n r).sort RL := by
  unfold rows
  rw [cells_eq]
  exact sorted_eq _ RL _ (by intro a b; simp [RL])

theorem cols_eq (n r : ℤ) : cols n r = (grid n r).sort CL := by
  unfold cols
  rw [cells_eq]
  exact sorted_eq _ CL _ (by intro a b; simp [CL])

theorem step (P : Cell → Prop) (x y : Cell) (zs : List Cell) :
    line P (x :: y :: zs) = cut P x y + line P (y :: zs) := by
  simp only [line, cost]

theorem flip (P : Cell → Prop) (x y : Cell) : cut P x y = cut P y x := by
  by_cases a : P x <;> by_cases b : P y <;> simp [cut,a,b]

theorem glue (P : Cell → Prop) (xs ys : List Cell) (x : Cell) :
    line P (xs ++ x :: ys) = line P (xs ++ [x]) + line P (x :: ys) := by
  induction xs with
  | nil => simp [line,cost]
  | cons a xs ih =>
    cases xs with
    | nil => simp [line,cost]
    | cons b zs =>
      simp only [List.cons_append, step] at ih ⊢
      omega

theorem reverse_cost (P : Cell → Prop) (T : List Cell) :
    line P T.reverse = line P T := by
  induction T with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      rw [List.reverse_cons] at ih
      change line P (ys.reverse ++ b :: [a]) = _
      rw [glue, ih, step, step P a, flip P b a]
      simp [line, cost, add_comm]

theorem zip_cost (S T : List Cell) :
    amount S T = line (fun x => x ∈ S) T := by
  induction T with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      rw [step, ← ih]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp [amount, cut, ha, hb]

end
end LiteralBand

/-- Upper task. One permutation, then every prefix of it. -/
theorem literal_upper :
    ∀ n r : ℤ, 2*r ≤ n → 4 ≤ r →
  let J := Finset.range n.toNat
  let V := (((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))).toList
  let R := V.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
  let C := (V.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).reverse
  let cost := fun (S T : List (ℤ × ℤ)) =>
    ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum
  let cut := fun (s : List (ℤ × ℤ)) (k : ℕ) => cost (s.take k) R + cost (s.take k) C
  ∃ s : List (ℤ × ℤ), s.Perm R ∧ ∀ k : ℕ, cut s k ≤ 4*r-6 := by
  classical
  intro n r size wide
  change ∃ s : List BandRise.Cell, s.Perm (LiteralBand.rows n r) ∧ ∀ k : ℕ,
    LiteralBand.amount (s.take k) (LiteralBand.rows n r) +
    LiteralBand.amount (s.take k) (LiteralBand.cols n r).reverse ≤ 4*r-6
  rw [LiteralBand.rows_eq, LiteralBand.cols_eq]
  refine ⟨BandRise.schedule n r, ?_, ?_⟩
  · exact (Finset.sort_perm_toList _ (BandRise.EarlierEq n)).trans
      (Finset.sort_perm_toList _ BandRise.RL).symm
  intro k
  rw [LiteralBand.zip_cost, LiteralBand.zip_cost, LiteralBand.reverse_cost]
  exact BandRise.upper size wide k

theorem OG.S645c82f2a69ad9336184150c5d2e6369 : ∀ n r : ℤ, 2*r ≤ n → 4 ≤ r →
  let J := Finset.range n.toNat
  let V := (((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))).toList
  let R := V.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
  let C := (V.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).reverse
  let cost := fun (S T : List (ℤ × ℤ)) =>
    ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum
  let cut := fun (s : List (ℤ × ℤ)) (k : ℕ) => cost (s.take k) R + cost (s.take k) C
  ∃ s : List (ℤ × ℤ), s.Perm R ∧ ∀ k : ℕ, cut s k ≤ 4*r-6 := by
  exact literal_upper
