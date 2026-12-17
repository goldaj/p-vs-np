import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace BandCycles
open Finset

/-- Required intersections. The backward range is one longer because
    wrap cells belong to the preceding row cycle. -/
def Meet (m b i j : ℕ) : Prop :=
  (i ≤ j ∧ j ≤ i + b) ∨ (j < i ∧ m + j ≤ i + b + 1)

def Separated (m b : ℕ) (I Z : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ Z, ¬ Meet m b i j

/-- Opposite pure cycles leave b indices unclaimed. At equality neither
    extreme index is among those unclaimed. -/
theorem gap {m b : ℕ} {I Z : Finset ℕ}
    (hi : I ⊆ range m) (hz : Z ⊆ range m)
    (si : I.Nonempty) (sz : Z.Nonempty) (sep : Separated m b I Z) :
    I.card + Z.card + b ≤ m ∧
    (I.card + Z.card + b = m → 0 ∈ I ∪ Z ∧ m - 1 ∈ I ∪ Z) := by
  have dis : Disjoint I Z := by
    refine disjoint_left.mpr ?_
    intro x h g
    exact sep x h x g (Or.inl ⟨le_rfl, Nat.le_add_right _ _⟩)
  have size := card_union_of_disjoint dis
  by_cases forward : ∃ i ∈ I, ∃ j ∈ Z, i ≤ j
  · obtain ⟨i, ii, j, jj, order⟩ := forward
    let A := I.filter fun x => x ≤ j
    have ne : A.Nonempty := ⟨i, mem_filter.mpr ⟨ii, order⟩⟩
    let u := A.max' ne
    have hu : u ∈ I ∧ u ≤ j := mem_filter.mp (max'_mem A ne)
    have ends : u + b < j := by
      exact Nat.lt_of_not_ge fun bad => sep u hu.1 j jj (Or.inl ⟨hu.2, bad⟩)
    have jm := mem_range.mp (hz jj)
    let D := Ico (u + 1) (u + 1 + b)
    have bounds : ∀ x ∈ D, u < x ∧ x ≤ u + b := by
      intro x hx
      have hh := mem_Ico.mp hx
      omega
    have free : Disjoint (I ∪ Z) D := by
      refine disjoint_left.mpr ?_
      intro x hx dx
      obtain ⟨left, right⟩ := bounds x dx
      rcases mem_union.mp hx with ix | zx
      · have le : x ≤ u := le_max' A x (mem_filter.mpr ⟨ix, by omega⟩)
        omega
      · exact sep u hu.1 x zx (Or.inl ⟨left.le, right⟩)
    have sub : I ∪ Z ∪ D ⊆ range m := by
      intro x hx
      rcases mem_union.mp hx with ix | dx
      · exact union_subset hi hz ix
      · have h := bounds x dx
        exact mem_range.mpr (by omega)
    have num : D.card = b := by
      unfold D
      rw [Nat.card_Ico]
      omega
    have cnt : (I ∪ Z ∪ D).card = I.card + Z.card + b := by
      rw [card_union_of_disjoint free, size, num]
    have cap := card_le_card sub
    rw [cnt, card_range] at cap
    refine ⟨cap, ?_⟩
    intro tight
    have eq : I ∪ Z ∪ D = range m := eq_of_subset_of_card_le sub (by
      rw [card_range, cnt, tight])
    have get : ∀ x, x < m → (x = 0 ∨ x = m - 1) → x ∈ I ∪ Z := by
      intro x xm edge
      have hx : x ∈ I ∪ Z ∪ D := eq.symm ▸ (mem_range.mpr xm)
      rcases mem_union.mp hx with h | h
      · exact h
      · have w := bounds x h
        omega
    exact ⟨get 0 (by omega) (Or.inl rfl), get (m-1) (by omega) (Or.inr rfl)⟩
  · let u := I.max' si
    let z := Z.min' sz
    have iu : u ∈ I := max'_mem I si
    have zz : z ∈ Z := min'_mem Z sz
    have rev : ∀ i ∈ I, ∀ j ∈ Z, j < i := by
      intro i ii j jj
      exact Nat.lt_of_not_ge fun bad => forward ⟨i, ii, j, jj, bad⟩
    have zu := rev u iu z zz
    have far : u + b + 1 < m + z :=
      Nat.lt_of_not_ge fun bad => sep u iu z zz (Or.inr ⟨zu, bad⟩)
    have sub : I ∪ Z ⊆ Ico z (u+1) := by
      intro x xmem
      refine mem_Ico.mpr ?_
      rcases mem_union.mp xmem with ix | zx
      · exact ⟨(rev x ix z zz).le, Nat.lt_succ_of_le (le_max' I x ix)⟩
      · exact ⟨min'_le Z x zx, Nat.lt_succ_of_le (rev u iu x zx).le⟩
    have small := card_le_card sub
    rw [size, Nat.card_Ico] at small
    constructor
    · omega
    · intro impossible
      omega

/-- Indices of cycles with every vertex already scheduled (black)
    or every vertex still to come (white). -/
structure State where
  br : Finset ℕ
  wr : Finset ℕ
  bc : Finset ℕ
  wc : Finset ℕ

structure Valid (m b : ℕ) (s : State) : Prop where
  br : s.br ⊆ range m
  wr : s.wr ⊆ range m
  bc : s.bc ⊆ range m
  wc : s.wc ⊆ range m
  row : Disjoint s.br s.wr
  col : Disjoint s.bc s.wc
  bw : Separated m b s.br s.wc
  wb : Separated m b s.wr s.bc

/-- At most 2b of the 2m cycles are mixed. -/
def Low (m b : ℕ) (s : State) : Prop :=
  2 * m ≤ s.br.card + s.wr.card + s.bc.card + s.wc.card + 2 * b

def Absent (m : ℕ) (a : Finset ℕ) : Prop := 0 ∉ a ∧ m - 1 ∉ a

def Safe (m : ℕ) (s : State) : Prop :=
  2 ≤ s.wr.card ∧ 2 ≤ s.wc.card ∧ (Absent m s.br ∨ Absent m s.bc)

/-- A single cell meets at most one cycle of each family. Only these
    consequences of that fact are needed for the induction. -/
structure Step (m : ℕ) (s t : State) : Prop where
  wr : s.wr.card ≤ t.wr.card + 1
  wc : s.wc.card ≤ t.wc.card + 1
  br : Absent m s.br → 0 ∈ t.br → m - 1 ∈ t.br → False
  bc : Absent m s.bc → 0 ∈ t.bc → m - 1 ∈ t.bc → False

theorem extremes {m b : ℕ} {s : State} (size : 2*b + 3 ≤ m) (pos : 1 ≤ b)
    (vs : Valid m b s) (low : Low m b s)
    (br : s.br.Nonempty) (wr : s.wr.Nonempty) (bc : s.bc.Nonempty) (wc : s.wc.Nonempty) :
    (0 ∈ s.br ∧ m-1 ∈ s.br ∧ 0 ∈ s.bc ∧ m-1 ∈ s.bc) ∨
    (0 ∈ s.wr ∧ m-1 ∈ s.wr ∧ 0 ∈ s.wc ∧ m-1 ∈ s.wc) := by
  obtain ⟨le1, h1⟩ := gap vs.br vs.wc br wc vs.bw
  obtain ⟨le2, h2⟩ := gap vs.wr vs.bc wr bc vs.wb
  unfold Low at low
  obtain ⟨e0, el⟩ := h1 (by omega)
  obtain ⟨f0, fl⟩ := h2 (by omega)
  have both : ∀ i, i ∈ s.br ∪ s.wc → i ∈ s.wr ∪ s.bc →
      (i ∈ s.br ∧ i ∈ s.bc) ∨ (i ∈ s.wr ∧ i ∈ s.wc) := by
    intro i p q
    rcases mem_union.mp p with rb | cw
    · rcases mem_union.mp q with rw | cb
      · exact (disjoint_left.mp vs.row rb rw).elim
      · exact Or.inl ⟨rb, cb⟩
    · rcases mem_union.mp q with rw | cb
      · exact Or.inr ⟨rw, cw⟩
      · exact (disjoint_left.mp vs.col cb cw).elim
  have bridge : Meet m b (m-1) 0 := Or.inr ⟨by omega, by omega⟩
  rcases both 0 e0 f0 with ⟨r,c⟩ | ⟨r,c⟩
  · rcases both (m-1) el fl with ⟨u,v⟩ | ⟨u,_⟩
    · exact Or.inl ⟨r,u,c,v⟩
    · exact (vs.wb _ u _ c bridge).elim
  · rcases both (m-1) el fl with ⟨u,_⟩ | ⟨u,v⟩
    · exact (vs.bw _ u _ c bridge).elim
    · exact Or.inr ⟨r,u,c,v⟩

theorem two_members {m : ℕ} {s : Finset ℕ} (size : 2 ≤ m)
    (h : 0 ∈ s) (k : m - 1 ∈ s) : 2 ≤ s.card := by
  have sub : ({0, m - 1} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h
    · exact k
  have le := card_le_card sub
  rw [card_pair (by omega : 0 ≠ m - 1)] at le
  exact le

theorem remain_safe {m b : ℕ} {s t : State} (size : 2*b + 3 ≤ m)
    (pos : 1 ≤ b) (prev : Safe m s) (st : Step m s t) (v : Valid m b t)
    (small : Low m b t) : Safe m t := by
  obtain ⟨rw, cw, absent⟩ := prev
  have rw' := st.wr
  have cw' := st.wc
  have wr : t.wr.Nonempty := card_pos.mp (by omega)
  have wc : t.wc.Nonempty := card_pos.mp (by omega)
  have bound : ∀ a : Finset ℕ, a ⊆ range m → a.card ≤ m := by
    intro a sub
    simpa using card_le_card sub
  by_cases tr : t.br.Nonempty
  · by_cases tc : t.bc.Nonempty
    · rcases extremes size pos v small tr wr tc wc with black | white
      · obtain ⟨r,u,c,w⟩ := black
        rcases absent with a | a
        · exact (st.br a r u).elim
        · exact (st.bc a c w).elim
      · obtain ⟨r,u,c,w⟩ := white
        refine ⟨two_members (by omega) r u, two_members (by omega) c w, Or.inl ?_⟩
        exact ⟨fun h => disjoint_left.mp v.row h r, fun h => disjoint_left.mp v.row h u⟩
    · have eq := not_nonempty_iff_eq_empty.mp tc
      have g := (gap v.br v.wc tr wc v.bw).1
      have h := bound _ (union_subset v.br v.wr)
      rw [card_union_of_disjoint v.row] at h
      unfold Low at small
      rw [eq, card_empty] at small
      exact ⟨by omega, by omega, Or.inr (by simp [Absent, eq])⟩
  · have eq := not_nonempty_iff_eq_empty.mp tr
    have h := bound _ (union_subset v.bc v.wc)
    rw [card_union_of_disjoint v.col] at h
    unfold Low at small
    rw [eq, card_empty] at small
    refine ⟨by omega, ?_, Or.inl (by simp [Absent, eq])⟩
    by_cases tc : t.bc.Nonempty
    · have g := (gap v.wr v.bc wr tc v.wb).1
      omega
    · have eqc := not_nonempty_iff_eq_empty.mp tc
      rw [eqc, card_empty] at small
      have := bound _ v.wr
      omega

/-- No sequence from all white to all black has at most 2b mixed
    cycles throughout. The result even allows any start satisfying Safe. -/
theorem crossing {m b N : ℕ} (size : 2*b + 3 ≤ m) (pos : 1 ≤ b)
    (s : ℕ → State) (start : Safe m (s 0)) (finish : (s N).wr = ∅)
    (steps : ∀ i, i < N → Step m (s i) (s (i+1)))
    (valid : ∀ i, i ≤ N → Valid m b (s i)) :
    ∃ i ≤ N, ¬ Low m b (s i) := by
  by_contra none
  have low : ∀ i, i ≤ N → Low m b (s i) := by
    intro i h
    by_contra bad
    exact none ⟨i,h,bad⟩
  have inv : ∀ i, i ≤ N → Safe m (s i) := by
    intro i
    induction i with
    | zero => exact fun _ => start
    | succ i ih =>
      intro h
      exact remain_safe size pos (ih (by omega)) (steps i h) (valid _ h) (low _ h)
  have last := (inv N le_rfl).1
  rw [finish,card_empty] at last
  omega

/- Realizing the state model on the actual retained coordinates.
   The grid side is m+1 and the band width is b+2. -/
abbrev Cell := ℕ × ℕ
abbrev Family := ℕ → Cell → Prop

def InBand (m b : ℕ) (x : Cell) : Prop :=
  x.1 ≤ m ∧ x.2 ≤ m ∧
   ((x.1 ≤ x.2 ∧ x.2 ≤ x.1 + b + 1) ∨
    (x.2 < x.1 ∧ m + x.2 ≤ x.1 + b))

def Row (m b : ℕ) : Family := fun i x =>
  InBand m b x ∧ ((x.1 = i ∧ i < x.2) ∨ (x.1 = i+1 ∧ x.2 ≤ i+1))

def Col (m b : ℕ) : Family := fun j x =>
  InBand m b x ∧ ((x.2 = j ∧ j ≤ x.1) ∨ (x.2 = j+1 ∧ x.1 ≤ j))

theorem shared {m b i j : ℕ} (hi : i < m) (hj : j < m) (h : Meet m b i j) :
    ∃ x, Row m b i x ∧ Col m b j x := by
  rcases h with h | h
  · have hb : InBand m b (i,j+1) :=
      ⟨hi.le, hj, Or.inl ⟨h.1.trans (Nat.le_succ j), Nat.succ_le_succ h.2⟩⟩
    exact ⟨(i,j+1), ⟨hb, Or.inl ⟨rfl, Nat.lt_succ_of_le h.1⟩⟩,
      ⟨hb, Or.inr ⟨rfl, h.1⟩⟩⟩
  · have le : m + j ≤ (i+1) + b := by omega
    have hb : InBand m b (i+1,j) :=
      ⟨hi, hj.le, Or.inr ⟨Nat.lt_succ_of_le h.1.le, le⟩⟩
    exact ⟨(i+1,j), ⟨hb, Or.inr ⟨rfl, h.1.le.trans (Nat.le_succ i)⟩⟩,
      ⟨hb, Or.inl ⟨rfl, h.1.le.trans (Nat.le_succ i)⟩⟩⟩

def UniqueAt (F : Family) : Prop := ∀ i j x, F i x → F j x → i = j

theorem row_unique (m b : ℕ) : UniqueAt (Row m b) := by
  intro i j x a c
  simp only [Row] at a c
  omega

theorem col_unique (m b : ℕ) : UniqueAt (Col m b) := by
  intro i j x a c
  simp only [Col] at a c
  omega

noncomputable def mono (m : ℕ) (F : Family) (P : Cell → Prop) : Finset ℕ := by
  classical
  exact (range m).filter (fun i => ∀ x, F i x → P x)

theorem mem_mono {m i : ℕ} {F : Family} {P : Cell → Prop} :
    i ∈ mono m F P ↔ i < m ∧ ∀ x, F i x → P x := by
  classical
  simp only [mono, mem_filter, mem_range]

def white (P : Cell → Prop) (x : Cell) : Prop := ¬ P x

noncomputable def state (m b : ℕ) (P : Cell → Prop) : State :=
  ⟨mono m (Row m b) P, mono m (Row m b) (white P),
   mono m (Col m b) P, mono m (Col m b) (white P)⟩

theorem mono_sub (m : ℕ) (F : Family) (P : Cell → Prop) : mono m F P ⊆ range m :=
  fun _ h => mem_range.mpr (mem_mono.mp h).1

theorem state_valid (m b : ℕ) (P : Cell → Prop) : Valid m b (state m b P) := by
  refine ⟨mono_sub _ _ _, mono_sub _ _ _, mono_sub _ _ _, mono_sub _ _ _,
    disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro i p q
    obtain ⟨x, hit, _⟩ := shared (b := b) (mem_mono.mp p).1 (mem_mono.mp p).1
      (Or.inl ⟨le_rfl, Nat.le_add_right _ _⟩)
    exact (mem_mono.mp q).2 x hit ((mem_mono.mp p).2 x hit)
  · intro j p q
    obtain ⟨x, _, hit⟩ := shared (b := b) (mem_mono.mp p).1 (mem_mono.mp p).1
      (Or.inl ⟨le_rfl, Nat.le_add_right _ _⟩)
    exact (mem_mono.mp q).2 x hit ((mem_mono.mp p).2 x hit)
  · intro i p j q h
    obtain ⟨x, r, c⟩ := shared (mem_mono.mp p).1 (mem_mono.mp q).1 h
    exact (mem_mono.mp q).2 x c ((mem_mono.mp p).2 x r)
  · intro i p j q h
    obtain ⟨x, r, c⟩ := shared (mem_mono.mp p).1 (mem_mono.mp q).1 h
    exact (mem_mono.mp p).2 x r ((mem_mono.mp q).2 x c)

/-- Repeating a state or inserting one cell are both allowed. -/
def OneCell (P Q : Cell → Prop) : Prop :=
  ∃ v, ∀ x, x ≠ v → (P x ↔ Q x)

theorem one_white {P Q : Cell → Prop} (step : OneCell P Q) :
    OneCell (white P) (white Q) := by
  obtain ⟨v,h⟩ := step
  exact ⟨v, fun x ne => not_congr (h x ne)⟩

theorem one_difference {F : Family} (uniq : UniqueAt F)
    {P Q : Cell → Prop} (step : OneCell P Q) (m : ℕ) :
    (mono m F P \ mono m F Q).card ≤ 1 := by
  obtain ⟨v,h⟩ := step
  have hit : ∀ i ∈ mono m F P \ mono m F Q, F i v := by
    intro i p
    obtain ⟨ip, nq⟩ := mem_sdiff.mp p
    obtain ⟨im, allp⟩ := mem_mono.mp ip
    by_contra no
    apply nq
    refine mem_mono.mpr ⟨im, ?_⟩
    intro x xi
    have ne : x ≠ v := fun eq => no (eq ▸ xi)
    exact (h x ne).mp (allp x xi)
  exact card_le_one.mpr fun i hi j hj => uniq i j v (hit i hi) (hit j hj)

theorem lose_one {F : Family} (uniq : UniqueAt F)
    {P Q : Cell → Prop} (step : OneCell P Q) (m : ℕ) :
    (mono m F P).card ≤ (mono m F Q).card + 1 := by
  have sub : mono m F P ⊆ mono m F Q ∪ (mono m F P \ mono m F Q) := by
    intro i hi
    by_cases q : i ∈ mono m F Q
    · exact mem_union.mpr (Or.inl q)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,q⟩))
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (one_difference uniq step m) _))

theorem gain_one {F : Family} (uniq : UniqueAt F)
    {P Q : Cell → Prop} (step : OneCell P Q) {m : ℕ} (size : 2 ≤ m)
    (none : Absent m (mono m F P)) (l : 0 ∈ mono m F Q) (r : m-1 ∈ mono m F Q) : False := by
  obtain ⟨v,h⟩ := step
  have rev : OneCell Q P := ⟨v, fun x ne => (h x ne).symm⟩
  have few := one_difference uniq rev m
  have many := two_members (s := mono m F Q \ mono m F P) size
    (mem_sdiff.mpr ⟨l,none.1⟩) (mem_sdiff.mpr ⟨r,none.2⟩)
  omega

theorem state_step {m b : ℕ} (size : 2 ≤ m) {P Q : Cell → Prop}
    (step : OneCell P Q) : Step m (state m b P) (state m b Q) :=
  ⟨lose_one (row_unique _ _) (one_white step) _,
   lose_one (col_unique _ _) (one_white step) _,
   gain_one (row_unique _ _) step size, gain_one (col_unique _ _) step size⟩

noncomputable def mixed (m : ℕ) (F : Family) (P : Cell → Prop) : Finset ℕ :=
  range m \ (mono m F P ∪ mono m F (white P))

/-- The order-independent lower bound on the number of mixed cycles,
    with all membership tests given directly on retained cells. -/
theorem mixed_peak (m b N : ℕ) (size : 2*b + 3 ≤ m) (pos : 1 ≤ b)
    (P : ℕ → Cell → Prop)
    (start : ∀ x, InBand m b x → ¬ P 0 x)
    (finish : ∀ x, InBand m b x → P N x)
    (steps : ∀ i, i < N → OneCell (P i) (P (i+1))) :
    ∃ i ≤ N, 4*b + 2 ≤ 2*((mixed m (Row m b) (P i)).card +
      (mixed m (Col m b) (P i)).card) := by
  let s := fun i => state m b (P i)
  have initR : (s 0).wr = range m := by
    refine Subset.antisymm (mono_sub _ _ _) ?_
    exact fun i h => mem_mono.mpr ⟨mem_range.mp h, fun x hx => start x hx.1⟩
  have initC : (s 0).wc = range m := by
    refine Subset.antisymm (mono_sub _ _ _) ?_
    exact fun i h => mem_mono.mpr ⟨mem_range.mp h, fun x hx => start x hx.1⟩
  have initB : (s 0).br = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i ib
    have wh : i ∈ (s 0).wr := initR.symm ▸ (mono_sub _ _ _ ib)
    exact disjoint_left.mp (state_valid m b (P 0)).row ib wh
  have init : Safe m (s 0) := by
    unfold Safe
    rw [initR, initC, card_range]
    exact ⟨by omega, by omega, Or.inl (by simp [Absent, initB])⟩
  have final : (s N).wr = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i iw
    have black : i ∈ (s N).br := mem_mono.mpr
      ⟨(mem_mono.mp iw).1, fun x hx => finish x hx.1⟩
    exact disjoint_left.mp (state_valid m b (P N)).row black iw
  obtain ⟨i,hi,high⟩ := crossing size pos s init final
    (fun j hj => state_step (by omega) (steps j hj)) (fun j _ => state_valid _ _ _)
  have v : Valid m b (s i) := state_valid _ _ _
  refine ⟨i,hi,?_⟩
  change 4*b+2 ≤ 2 * ((range m \ ((s i).br ∪ (s i).wr)).card +
    (range m \ ((s i).bc ∪ (s i).wc)).card)
  rw [card_sdiff_of_subset (union_subset v.br v.wr),
      card_sdiff_of_subset (union_subset v.bc v.wc),
      card_union_of_disjoint v.row, card_union_of_disjoint v.col, card_range]
  unfold Low at high
  omega

end BandCycles

namespace BandRise
abbrev Cell := Int × Int

def Band (n r : Int) (p : Cell) : Prop :=
  0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
  p.2 < p.1 + r ∧ (p.1 ≤ p.2 ∨ n + p.2 < p.1 + r)

open scoped Classical
noncomputable section
open Finset
variable {n r : Int}

def cut (P : Cell → Prop) (x y : Cell) : Int :=
  if P x then (if P y then 0 else 1) else (if P y then 1 else 0)

def cost (P : Cell → Prop) (p : Cell) : List Cell → Int
  | [] => 0
  | q :: qs => cut P p q + cost P q qs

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

def line (P : Cell → Prop) : List Cell → Int
  | [] => 0
  | p :: xs => cost P p xs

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

namespace LiteralBand
open Finset BandRise
noncomputable section
open scoped Classical

variable {P : Cell → Prop} {R : Cell → Cell → Prop}

/-- A price at each cell equal to the transitions already crossed in
    the scan. A subinterval costs at least the change of its end bits. -/
structure Prices (P : Cell → Prop) (R : Cell → Cell → Prop)
    (L : List Cell) (v : Cell → ℤ) : Prop where
  range : ∀ x ∈ L, 0 ≤ v x ∧ v x ≤ line P L
  pay : ∀ x ∈ L, ∀ y ∈ L, R x y → cut P x y ≤ v y - v x

theorem nonneg (P : Cell → Prop) (x y : Cell) : 0 ≤ cut P x y := by
  unfold cut
  split <;> split <;> omega

theorem triangle (P : Cell → Prop) (x y z : Cell) :
    cut P x z ≤ cut P x y + cut P y z := by
  by_cases a : P x <;> by_cases b : P y <;> by_cases c : P z <;>
    simp [cut,a,b,c]

theorem prices (P : Cell → Prop) [Std.Antisymm R] {L : List Cell}
    (ordered : L.Pairwise R) : ∃ v, Prices P R L v := by
  induction L with
  | nil => exact ⟨fun _ => 0, by constructor <;> simp⟩
  | cons a xs ih =>
    cases xs with
    | nil =>
      refine ⟨fun _ => 0, ?_⟩
      constructor
      · simp [line,cost]
      · intro x hx y hy _
        simp only [List.mem_singleton] at hx hy
        subst x y
        by_cases f : P a <;> simp [cut,f]
    | cons b ys =>
      obtain ⟨v,hv⟩ := ih (List.pairwise_cons.mp ordered).2
      let w := fun x => if x = a then 0 else cut P a b + v x
      have nb := nonneg P a b
      have hb := hv.range b (by simp)
      refine ⟨w, ?_⟩
      constructor
      · intro x hx
        rw [step]
        by_cases same : x = a
        · simp only [w, ite_eq_left same]
          omega
        · have h := hv.range x ((List.mem_cons.mp hx).resolve_left same)
          simp only [w, ite_eq_right same]
          omega
      · intro x hx y hy le
        by_cases equal : x = y
        · subst y
          by_cases f : P x <;> simp [cut,f]
        have ne : y ≠ a := by
          intro e
          subst y
          have rev := List.rel_of_pairwise_cons ordered ((List.mem_cons.mp hx).resolve_left equal)
          exact equal (Std.Antisymm.antisymm _ _ le rev)
        have yt := (List.mem_cons.mp hy).resolve_left ne
        by_cases xa : x = a
        · subst x
          have bc : cut P b y ≤ v y - v b := by
            rcases List.mem_cons.mp yt with h|h
            · subst y
              by_cases f : P b <;> simp [cut,f]
            exact hv.pay b (by simp) y (List.mem_cons_of_mem _ h)
              (List.rel_of_pairwise_cons (List.pairwise_cons.mp ordered).2 h)
          have tri := triangle P a b y
          simp only [w, ite_eq_right ne, ite_true]
          omega
        · have bound := hv.pay x ((List.mem_cons.mp hx).resolve_left xa) y yt le
          simp only [w, ite_eq_right ne, ite_eq_right xa]
          omega

abbrev NatCell := BandCycles.Cell
def castCell (x : NatCell) : Cell := (x.1,x.2)
def diagonal (i : ℕ) : Cell := (i,i)
def above (i : ℕ) : Cell := (i,(i:ℤ)+1)

def mark (m : ℕ) (F : BandCycles.Family) (P : Cell → Prop) : Finset ℕ :=
  BandCycles.mixed m F (fun z => P (castCell z))

def toll (I : Finset ℕ) (i : ℕ) : ℤ := if i ∈ I then 2 else 0

/-- A mixed segment needs two cuts when joined to its return edge
    in the other scan. The two price functions may be different. -/
theorem segment (m i : ℕ) (F : BandCycles.Family) (P : Cell → Prop)
    (x y : Cell) (f g : Cell → ℤ)
    (ab : cut P x y ≤ f y - f x) (back : cut P x y ≤ g y - g x)
    (cover : ∀ z, F i z → cut P x (castCell z) ≤ f (castCell z) - f x ∧
        cut P (castCell z) y ≤ f y - f (castCell z)) :
    toll (mark m F P) i ≤ (f y + g y) - (f x + g x) := by
  unfold toll
  split
  next hi =>
    obtain ⟨r,h⟩ := mem_sdiff.mp hi
    have opposite : ∃ z, F i z ∧ ¬ (P x ↔ P (castCell z)) := by
      by_contra no
      apply h
      have same : ∀ z, F i z → (P x ↔ P (castCell z)) := by
        intro z hz
        by_contra bad
        exact no ⟨z,hz,bad⟩
      by_cases px : P x
      · exact mem_union.mpr (Or.inl (BandCycles.mem_mono.mpr
          ⟨mem_range.mp r, fun z f => (same z f).mp px⟩))
      exact mem_union.mpr (Or.inr (BandCycles.mem_mono.mpr
          ⟨mem_range.mp r, fun z f pz => px ((same z f).mpr pz)⟩))
    obtain ⟨z,hz,ne⟩ := opposite
    obtain ⟨left,right⟩ := cover z hz
    have change : 2 ≤ cut P x (castCell z) + cut P (castCell z) y + cut P x y := by
      by_cases a : P x <;> by_cases b : P (castCell z) <;> by_cases c : P y <;>
        simp [cut,a,b,c] at ne ⊢
    omega
  next =>
    have zero := nonneg P x y
    omega

variable {m b : ℕ} {n r : ℤ}

theorem band_int (en : n = (m:ℤ)+1) (er : r = (b:ℤ)+2)
    {z : NatCell} (h : BandCycles.InBand m b z) : Band n r (castCell z) := by
  simp only [BandCycles.InBand] at h
  simp only [Band,castCell]
  omega

theorem level (en : n = (m:ℤ)+1) (er : r = (b:ℤ)+2) (i : ℕ) (hi : i ≤ m) :
    Band n r (diagonal i) := by
  simp only [Band,diagonal]
  omega

theorem level_above (en : n = (m:ℤ)+1) (er : r = (b:ℤ)+2) (i : ℕ) (hi : i < m) :
    Band n r (above i) := by
  simp only [Band,above]
  omega

/-- Each row segment from (i,i+1) to (i+1,i+1) includes all its wrap
    cells. Dually the corresponding column segment starts at (i,i). -/
theorem one_level (en : n = (m:ℤ)+1) (er : r = (b:ℤ)+2)
    (P : Cell → Prop) (f g : Cell → ℤ)
    (row : ∀ x y, Band n r x → Band n r y → RL x y → cut P x y ≤ f y - f x)
    (col : ∀ x y, Band n r x → Band n r y → CL x y → cut P x y ≤ g y - g x)
    (i : ℕ) (hi : i < m) :
    toll (mark m (BandCycles.Row m b) P) i + toll (mark m (BandCycles.Col m b) P) i ≤
      (f (diagonal (i+1)) + g (diagonal (i+1))) - (f (diagonal i) + g (diagonal i)) := by
  have x := level en er i hi.le
  have y := level_above en er i hi
  have z := level en er (i+1) hi
  have rh := segment m i (BandCycles.Row m b) P (above i) (diagonal (i+1)) f g
    (row _ _ y z (by simp only [RL, diagonal, above]; omega))
    (col _ _ y z (by simp only [CL, diagonal, above]; omega))
    (by
      intro v hv
      have inside := band_int en er hv.1
      have rel := hv.2
      exact ⟨row _ _ y inside (by simp only [RL,above,castCell]; omega),
        row _ _ inside z (by simp only [RL,diagonal,castCell]; omega)⟩)
  have ch := segment m i (BandCycles.Col m b) P (diagonal i) (above i) g f
    (col _ _ x y (by simp only [CL, diagonal, above]; omega))
    (row _ _ x y (Or.inr ⟨rfl, by simp [diagonal,above]⟩))
    (by
      intro v hv
      have inside := band_int en er hv.1
      have rel := hv.2
      exact ⟨col _ _ x inside (by simp only [CL,diagonal,castCell]; omega),
        col _ _ inside y (by simp only [CL,above,castCell]; omega)⟩)
  omega

theorem total_toll (I : Finset ℕ) (h : I ⊆ range m) :
    (∑ i ∈ range m, toll I i) = 2 * (I.card:ℤ) := by
  have e : (∑ i ∈ range m, toll I i) = ∑ i ∈ I, toll I i := by
    symm
    apply sum_subset h
    intro x _ no
    simp [toll,no]
  rw [e]
  calc
    _ = ∑ _i ∈ I, (2:ℤ) := sum_congr rfl (fun i hi => by simp [toll,hi])
    _ = _ := by simp [mul_comm]

theorem telescope (s v : ℕ → ℤ) (m : ℕ)
    (h : ∀ i < m, s i ≤ v (i+1) - v i) :
    (∑ i ∈ range m, s i) ≤ v m - v 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have a := ih (fun i hi => h i (by omega))
    have b := h m (by omega)
    omega

theorem charge (en : n = (m:ℤ)+1) (er : r = (b:ℤ)+2) (P : Cell → Prop) :
    2 * ((mark m (BandCycles.Row m b) P).card +
      (mark m (BandCycles.Col m b) P).card : ℤ) ≤
    line P ((grid n r).sort RL) + line P ((grid n r).sort CL) := by
  let G := grid n r
  obtain ⟨f,hf⟩ := prices P (pairwise_sort G RL)
  obtain ⟨g,hg⟩ := prices P (pairwise_sort G CL)
  have member (L : Cell → Cell → Prop) [DecidableRel L] [Std.Total L]
      [IsTrans Cell L] [Std.Antisymm L] {x : Cell} (a : Band n r x) :
      x ∈ G.sort L := (mem_sort L).mpr ((mem_grid x).mpr a)
  have row := fun x y hx hy => hf.pay x (member RL hx) y (member RL hy)
  have col := fun x y hx hy => hg.pay x (member CL hx) y (member CL hy)
  have h := telescope _ (fun i => f (diagonal i) + g (diagonal i)) m
    (one_level en er P f g row col)
  have rsub : mark m (BandCycles.Row m b) P ⊆ range m := sdiff_subset
  have csub : mark m (BandCycles.Col m b) P ⊆ range m := sdiff_subset
  rw [sum_add_distrib, total_toll _ rsub, total_toll _ csub] at h
  have first := level en er 0 (Nat.zero_le m)
  have last := level en er m le_rfl
  have r0 := (hf.range _ (member RL first)).1
  have c0 := (hg.range _ (member CL first)).1
  have r1 := (hf.range _ (member RL last)).2
  have c1 := (hg.range _ (member CL last)).2
  change _ ≤ line P (G.sort RL) + line P (G.sort CL)
  omega

def prefixSet (s : List Cell) (k : ℕ) (x : NatCell) := castCell x ∈ s.take k

theorem once (s : List Cell) (k : ℕ) (before : k < s.length) :
    BandCycles.OneCell (prefixSet s k) (prefixSet s (k+1)) := by
  refine ⟨(s[k].1.toNat,s[k].2.toNat),?_⟩
  intro x diff
  have ne : castCell x ≠ s[k] := by
    intro e
    apply diff
    rw [← e]
    simp [castCell]
  unfold prefixSet
  rw [List.take_succ_eq_append_getElem before]
  simp only [List.mem_append, List.mem_singleton, ne, or_false]

theorem low (size : 2*r ≤ n) (wide : 3 ≤ r)
    (s : List Cell) (per : s.Perm ((grid n r).sort RL)) :
    ∃ k ≤ s.length, 4*r-6 ≤ line (fun x => x ∈ s.take k) ((grid n r).sort RL) +
        line (fun x => x ∈ s.take k) ((grid n r).sort CL) := by
  let m := n.toNat-1
  let b := r.toNat-2
  have en : n = (m:ℤ)+1 := by unfold m; omega
  have er : r = (b:ℤ)+2 := by unfold b; omega
  have all : ∀ x, BandCycles.InBand m b x → prefixSet s s.length x := by
    intro x h
    unfold prefixSet
    rw [List.take_length]
    exact per.mem_iff.mpr ((mem_sort RL).mpr ((mem_grid _).mpr (band_int en er h)))
  obtain ⟨k,hk,h⟩ := BandCycles.mixed_peak m b s.length (by omega) (by omega)
    (prefixSet s) (by intro x _; simp [prefixSet]) all (once s)
  refine ⟨k,hk,?_⟩
  let P := fun x => x ∈ s.take k
  change 4*b+2 ≤ 2*((mark m (BandCycles.Row m b) P).card +
    (mark m (BandCycles.Col m b) P).card) at h
  have e := charge en er P
  change 4*r-6 ≤ line P ((grid n r).sort RL) + line P ((grid n r).sort CL)
  omega

end
end LiteralBand

/-- Lower task. Every permutation has an actual prefix crossing the bound. -/
theorem literal_lower :
    ∀ n r : ℤ, 2*r ≤ n → 3 ≤ r →
  let J := Finset.range n.toNat
  let V := (((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))).toList
  let R := V.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
  let C := (V.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).reverse
  let cost := fun (S T : List (ℤ × ℤ)) =>
    ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum
  let cut := fun (s : List (ℤ × ℤ)) (k : ℕ) => cost (s.take k) R + cost (s.take k) C
  ∀ s : List (ℤ × ℤ), s.Perm R → ∃ k ≤ s.length, 4*r-6 ≤ cut s k := by
  classical
  intro n r size wide
  change ∀ s : List BandRise.Cell, s.Perm (LiteralBand.rows n r) →
    ∃ k ≤ s.length, 4*r-6 ≤ LiteralBand.amount (s.take k) (LiteralBand.rows n r) +
      LiteralBand.amount (s.take k) (LiteralBand.cols n r).reverse
  rw [LiteralBand.rows_eq,LiteralBand.cols_eq]
  intro s per
  obtain ⟨k,hk,h⟩ := LiteralBand.low size wide s per
  refine ⟨k,hk,?_⟩
  rw [LiteralBand.zip_cost, LiteralBand.zip_cost, LiteralBand.reverse_cost]
  exact h

theorem OG.S285e904ee0780ce44834a577c37468d7 : ∀ n r : ℤ, 2*r ≤ n → 3 ≤ r →
  let J := Finset.range n.toNat
  let V := (((J.product J).image (fun p => ((p.1 : ℤ),(p.2 : ℤ)))).filter
    (fun p => 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧
      p.2 < p.1+r ∧ (p.1 ≤ p.2 ∨ n+p.2 < p.1+r))).toList
  let R := V.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))
  let C := (V.mergeSort (fun a b => decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)))).reverse
  let cost := fun (S T : List (ℤ × ℤ)) =>
    ((T.zip T.tail).map (fun e => if (e.1 ∈ S ↔ e.2 ∈ S) then (0:ℤ) else 1)).sum
  let cut := fun (s : List (ℤ × ℤ)) (k : ℕ) => cost (s.take k) R + cost (s.take k) C
  ∀ s : List (ℤ × ℤ), s.Perm R → ∃ k ≤ s.length, 4*r-6 ≤ cut s k := by
  exact literal_lower
