import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/- Lower bound for the cutwidth of the cyclic band. This file begins after
   partitioning the two scans into the m row cycles and m column cycles.
   It takes only the stated intersections of cycles and the changes allowed
   by a single cell. It treats all m ≥ 2 b + 3, b ≥ 1 simultaneously. -/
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

/- Costs of the two literal scans, cut at their common diagonal cells.
   A path is specified by its endpoints and its list of interior cells. -/
noncomputable def delta (P : Cell → Prop) (x y : Cell) : ℕ := by
  classical
  exact if P x ↔ P y then 0 else 1

noncomputable def path (P : Cell → Prop) (x : Cell) (L : List Cell) (y : Cell) : ℕ :=
  match L with
  | [] => delta P x y
  | z :: rest => delta P x z + path P z rest y

def visits (x : Cell) (L : List Cell) (y z : Cell) : Prop :=
  z = x ∨ z ∈ L ∨ z = y

theorem tri (P : Cell → Prop) (x y z : Cell) :
    delta P x z ≤ delta P x y + delta P y z := by
  by_cases a : P x <;> by_cases b : P y <;> by_cases c : P z <;>
    simp [delta, a, b, c]

theorem path_bound (P : Cell → Prop) (x : Cell) (L : List Cell) (y : Cell) :
    delta P x y ≤ path P x L y := by
  induction L generalizing x with
  | nil => simp [path]
  | cons z rest ih =>
    rw [path]
    exact (tri P x z y).trans (Nat.add_le_add_left (ih z) _)

theorem path_via (P : Cell → Prop) (x : Cell) (L : List Cell) (y z : Cell)
    (hz : visits x L y z) : delta P x z + delta P z y ≤ path P x L y := by
  induction L generalizing x with
  | nil =>
    simp only [visits, List.not_mem_nil, false_or] at hz
    rcases hz with rfl | rfl <;> simp [path, delta]
  | cons u rest ih =>
    rcases hz with rfl | hz
    · simpa [delta] using path_bound P z (u :: rest) y
    · have h : visits u rest y z := by simpa [visits, or_assoc] using hz
      have a := ih u h
      have b := tri P x u z
      rw [path]
      omega

theorem cycle_cost {m i : ℕ} {F : Family} {P : Cell → Prop}
    (x : Cell) (L : List Cell) (y : Cell)
    (cover : ∀ z, F i z → visits x L y z)
    (hi : i ∈ mixed m F P) :
    2 ≤ path P x L y + delta P x y := by
  classical
  obtain ⟨r,h⟩ := mem_sdiff.mp hi
  have opp : ∃ z, F i z ∧ ¬ (P x ↔ P z) := by
    by_contra no
    apply h
    have same : ∀ z, F i z → (P x ↔ P z) := by
      intro z f
      by_contra bad
      exact no ⟨z,f,bad⟩
    by_cases px : P x
    · exact mem_union.mpr (Or.inl (mem_mono.mpr
        ⟨mem_range.mp r, fun z f => (same z f).mp px⟩))
    · exact mem_union.mpr (Or.inr (mem_mono.mpr
        ⟨mem_range.mp r, fun z f pz => px ((same z f).mpr pz)⟩))
  obtain ⟨z,hz,ne⟩ := opp
  have route := path_via P x L y z (cover z hz)
  have change : 2 ≤ delta P x z + delta P z y + delta P x y := by
    by_cases a : P x <;> by_cases b : P y <;> by_cases c : P z <;>
      simp [delta,a,b,c] at ne ⊢
  omega

theorem budget (g : ℕ → ℕ) (s A : Finset ℕ) (sub : A ⊆ s)
    (bound : ∀ i ∈ A, 2 ≤ g i) :
    2 * A.card ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have : A = ∅ := by simpa using sub
    simp [this]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have smaller : A.erase i ⊆ s := by
      intro j hj
      obtain ⟨ji,ja⟩ := mem_erase.mp hj
      exact (mem_insert.mp (sub ja)).resolve_left ji
    have old := ih _ smaller (fun j hj => bound j (mem_erase.mp hj).2)
    by_cases ia : i ∈ A
    · have h := bound i ia
      rw [card_erase_of_mem ia] at old
      omega
    · rw [erase_eq_of_notMem ia] at old
      omega

def d (i : ℕ) : Cell := (i,i)
def t (i : ℕ) : Cell := (i,i+1)

/-- Count the row scan and the forward column scan, with each split
    into consecutive sections between d i and d (i+1). The lists
    r i and c i give the interiors after removing the short edges. -/
noncomputable def scanCost (m : ℕ) (r c : ℕ → List Cell) (P : Cell → Prop) : ℕ :=
  (∑ i ∈ range m, (delta P (d i) (t i) + path P (t i) (r i) (d (i+1)))) +
  (∑ i ∈ range m, (path P (d i) (c i) (t i) + delta P (t i) (d (i+1))))

/-- The order inside each section is arbitrary. It is enough that each
    stated vertex occurs on the corresponding section. -/
theorem scan_peak (m b N : ℕ) (size : 2*b + 3 ≤ m) (pos : 1 ≤ b)
    (r c : ℕ → List Cell)
    (rows : ∀ i < m, ∀ x, Row m b i x → visits (t i) (r i) (d (i+1)) x)
    (cols : ∀ i < m, ∀ x, Col m b i x → visits (d i) (c i) (t i) x)
    (P : ℕ → Cell → Prop)
    (start : ∀ x, InBand m b x → ¬ P 0 x)
    (finish : ∀ x, InBand m b x → P N x)
    (steps : ∀ i, i < N → OneCell (P i) (P (i+1))) :
    ∃ k ≤ N, 4*b + 2 ≤ scanCost m r c (P k) := by
  obtain ⟨k,hk,h⟩ := mixed_peak m b N size pos P start finish steps
  let R := mixed m (Row m b) (P k)
  let C := mixed m (Col m b) (P k)
  have sr : R ⊆ range m := sdiff_subset
  have sc : C ⊆ range m := sdiff_subset
  have row := budget (fun i => path (P k) (t i) (r i) (d (i+1)) +
      delta (P k) (t i) (d (i+1))) _ _ sr
    (fun i hi => cycle_cost _ _ _ (rows i (mem_range.mp (sr hi))) hi)
  have col := budget (fun i => path (P k) (d i) (c i) (t i) +
      delta (P k) (d i) (t i)) _ _ sc
    (fun i hi => cycle_cost _ _ _ (cols i (mem_range.mp (sc hi))) hi)
  change 4*b + 2 ≤ 2*(R.card+C.card) at h
  refine ⟨k,hk,?_⟩
  unfold scanCost
  rw [sum_add_distrib] at row col
  rw [sum_add_distrib, sum_add_distrib]
  omega

end BandCycles
