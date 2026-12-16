/- Integer version of the offset argument for the four-seed question.
   A triangle is written in shore order. The proof uses only the Lean prelude. -/
namespace FourSeeds

inductive Shore where
  | A | B | C
  deriving DecidableEq

open Shore

structure System (V : Type) where
  side : V → Shore
  tri : V → V → V → Prop
  order : ∀ {a b c}, tri a b c → side a = A ∧ side b = B ∧ side c = C
  incident : ∀ v, ∃ a b c, tri a b c ∧ (v = a ∨ v = b ∨ v = c)

variable {V : Type} (H : System V)

structure Cover (k : Int) (X : V → Int) : Prop where
  nonneg : ∀ v, 0 ≤ X v
  sum : ∀ {a b c}, H.tri a b c → X a + X b + X c = k

def unit (i : Shore) (v : V) : Int := if H.side v = i then 1 else 0

def Anchor (E F : V → Int) : Prop :=
  ∃ u v, H.side u = H.side v ∧ E u = 1 ∧ E v = 0 ∧ F u = F v

variable {H} {X E F : V → Int} {k p q : Int} {s : Shore → Int}

theorem upper (h : Cover H k X) (v : V) : X v ≤ k := by
  obtain ⟨a,b,c,ht,hv⟩ := H.incident v
  have ha := h.nonneg a
  have hb := h.nonneg b
  have hc := h.nonneg c
  have eq := h.sum ht
  rcases hv with rfl | rfl | rfl <;> omega

theorem binary (h : Cover H 1 E) (v : V) : E v = 0 ∨ E v = 1 := by
  have := upper h v
  have := h.nonneg v
  omega

theorem unit_cover (H : System V) (i : Shore) : Cover H 1 (unit H i) := by
  constructor
  · intro v
    unfold unit
    split <;> decide
  · intro a b c ht
    obtain ⟨ha,hb,hc⟩ := H.order ht
    cases i <;> simp [unit, ha, hb, hc]

-- A binary cover separating two seeds has a zero on every shore.
theorem zero_on_each (e : Cover H 1 E) (anchor : Anchor H E F) (i : Shore) :
    ∃ v, H.side v = i ∧ E v = 0 := by
  obtain ⟨u,v,hs,hu,hv,_⟩ := anchor
  by_cases same : H.side u = i
  · exact ⟨v, hs.symm.trans same, hv⟩
  obtain ⟨a,b,c,ht,hpos⟩ := H.incident u
  obtain ⟨ha,hb,hc⟩ := H.order ht
  have sa := e.nonneg a
  have sb := e.nonneg b
  have sc := e.nonneg c
  have ht' := e.sum ht
  cases i with
  | A =>
    refine ⟨a, ha, ?_⟩
    rcases hpos with rfl | rfl | rfl
    · exact False.elim (same ha)
    · omega
    · omega
  | B =>
    refine ⟨b, hb, ?_⟩
    rcases hpos with rfl | rfl | rfl
    · omega
    · exact False.elim (same hb)
    · omega
  | C =>
    refine ⟨c, hc, ?_⟩
    rcases hpos with rfl | rfl | rfl
    · omega
    · omega
    · exact False.elim (same hc)

def Offsets (H : System V) (X E F : V → Int) (p q : Int) (s : Shore → Int) : Prop :=
  ∀ v, X v = p * E v + q * F v + s (H.side v)

-- A derivation follows two already determined parents to the third vertex.
inductive Derived (H : System V) (seed : V → Prop) : V → Prop
  | initial {v} (h : seed v) : Derived H seed v
  | tipA {a b c} (tri : H.tri a b c) (hb : Derived H seed b)
      (hc : Derived H seed c) : Derived H seed a
  | tipB {a b c} (tri : H.tri a b c) (ha : Derived H seed a)
      (hc : Derived H seed c) : Derived H seed b
  | tipC {a b c} (tri : H.tri a b c) (ha : Derived H seed a)
      (hb : Derived H seed b) : Derived H seed c

theorem propagate {D : V → Int} {seed : V → Prop}
    (init : ∀ v, seed v → D v = s (H.side v))
    (total : ∀ {a b c}, H.tri a b c → D a + D b + D c = s A + s B + s C)
    {v : V} (hv : Derived H seed v) : D v = s (H.side v) := by
  induction hv with
  | initial h => exact init _ h
  | tipA ht _ _ ihb ihc =>
    obtain ⟨ha,hb,hc⟩ := H.order ht
    have eq := total ht
    rw [hb] at ihb
    rw [hc] at ihc
    rw [ha]
    omega
  | tipB ht _ _ iha ihc =>
    obtain ⟨ha,hb,hc⟩ := H.order ht
    have eq := total ht
    rw [ha] at iha
    rw [hc] at ihc
    rw [hb]
    omega
  | tipC ht _ _ iha ihb =>
    obtain ⟨ha,hb,hc⟩ := H.order ht
    have eq := total ht
    rw [ha] at iha
    rw [hb] at ihb
    rw [hc]
    omega

theorem offsets_from_seeds {seed : V → Prop} (all : ∀ v, Derived H seed v)
    (x : Cover H k X) (e : Cover H 1 E) (f : Cover H 1 F)
    (init : ∀ v, seed v → X v - p * E v - q * F v = s (H.side v))
    (sum : s A + s B + s C = k - p - q) : Offsets H X E F p q s := by
  let D := fun v => X v - p * E v - q * F v
  have total : ∀ {a b c}, H.tri a b c → D a + D b + D c = s A + s B + s C := by
    intro a b c ht
    have u1 := congrArg (fun z => p * z) (e.sum ht)
    have u2 := congrArg (fun z => q * z) (f.sum ht)
    simp only [Int.mul_add, Int.mul_one] at u1 u2
    have eq := x.sum ht
    dsimp [D]
    omega
  intro v
  have eq := propagate init total (all v)
  omega

theorem bound (x : Cover H k X) (e : Cover H 1 E) (f : Cover H 1 F)
    (anchor : Anchor H E F) (off : Offsets H X E F p q s)
    (hq : 0 ≤ q) (i : Shore) : -s i ≤ q := by
  obtain ⟨v, hv, he⟩ := zero_on_each e anchor i
  have hx := x.nonneg v
  rw [off v, hv, he, Int.mul_zero] at hx
  rcases binary f v with hf | hf <;> simp [hf] at hx <;> omega

theorem negative_covers (x : Cover H k X) (e : Cover H 1 E) (f : Cover H 1 F)
    (off : Offsets H X E F p q s) {i : Shore} (hi : s i < 0) (v : V) :
    unit H i v ≤ E v + F v := by
  have hx := x.nonneg v
  rw [off v] at hx
  have he := e.nonneg v
  have hf := f.nonneg v
  unfold unit
  split
  · rename_i h
    rw [h] at hx
    by_cases hz : E v = 0 ∧ F v = 0
    · simp [hz.1, hz.2] at hx
      omega
    · omega
  · omega

theorem repair (x : Cover H k X) (e : Cover H 1 E) (f : Cover H 1 F)
    (off : Offsets H X E F p q s) {i : Shore} (hi : s i < 0) :
    Cover H 1 (fun v => E v + F v - unit H i v) := by
  constructor
  · intro v
    have := negative_covers x e f off hi v
    omega
  · intro a b c ht
    have := e.sum ht
    have := f.sum ht
    have := (unit_cover H i).sum ht
    omega

-- Two deficient shores would use up both units on every triangle.
theorem unique_negative (x : Cover H k X) (e : Cover H 1 E) (f : Cover H 1 F)
    (anchor : Anchor H E F) (off : Offsets H X E F p q s)
    {i j : Shore} (hi : s i < 0) (hj : s j < 0) : i = j := by
  by_cases hne : i = j
  · exact hne
  let Z := fun v => E v + F v - unit H i v - unit H j v
  have z : Cover H 0 Z := by
    constructor
    · intro v
      have a := negative_covers x e f off hi v
      have b := negative_covers x e f off hj v
      by_cases hvi : H.side v = i
      · have hvj : H.side v ≠ j := fun h => hne (hvi.symm.trans h)
        simp only [Z, unit, ite_eq_right hvj, ite_eq_left hvi] at a ⊢
        omega
      · simp only [Z, unit, ite_eq_right hvi] at b ⊢
        omega
    · intro a b c ht
      have := e.sum ht
      have := f.sum ht
      have := (unit_cover H i).sum ht
      have := (unit_cover H j).sum ht
      dsimp [Z]
      omega
  obtain ⟨u,v,hs,hu,hv,hf⟩ := anchor
  have gu := upper z u
  have gv := z.nonneg v
  simp only [Z, unit, hs, hu, hv, hf] at gu gv
  omega

theorem decompose (x : Cover H k X) (e : Cover H 1 E) (f : Cover H 1 F)
    (ae : Anchor H E F) (af : Anchor H F E)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (off : Offsets H X E F p q s) :
    ∃ (G : V → Int) (a b t : Int) (r : Shore → Int),
      Cover H 1 G ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ t ∧ (∀ i, 0 ≤ r i) ∧
      a + b + t + (r A + r B + r C) = k ∧
      ∀ v, X v = a * E v + b * F v + t * G v + r (H.side v) := by
  have total : p + q + (s A + s B + s C) = k := by
    obtain ⟨u,_⟩ := ae
    obtain ⟨a,b,c,ht,_⟩ := H.incident u
    obtain ⟨ha,hb,hc⟩ := H.order ht
    have u1 := congrArg (fun z => p * z) (e.sum ht)
    have u2 := congrArg (fun z => q * z) (f.sum ht)
    simp only [Int.mul_add, Int.mul_one] at u1 u2
    have eq := x.sum ht
    rw [off a, off b, off c, ha, hb, hc] at eq
    omega
  by_cases ok : ∀ i, 0 ≤ s i
  · refine ⟨E,p,q,0,s,e,hp,hq,by decide,ok,?_,?_⟩
    · omega
    · intro v
      simpa using off v
  · have neg : ∃ i, s i < 0 := by
      by_cases ha : s A < 0
      · exact ⟨A,ha⟩
      by_cases hb : s B < 0
      · exact ⟨B,hb⟩
      by_cases hc : s C < 0
      · exact ⟨C,hc⟩
      exact False.elim (ok (by intro i; cases i <;> omega))
    obtain ⟨i,hi⟩ := neg
    have hq' := bound x e f ae off hq i
    have off' : Offsets H X F E q p s := by
      intro v
      rw [off v, Int.add_comm (p * E v)]
    have hp' := bound x f e af off' hp i
    let r : Shore → Int := fun j => if j = i then 0 else s j
    refine ⟨_,p+s i,q+s i,-s i,r,repair x e f off hi,by omega,by omega,by omega,?_,?_,?_⟩
    · intro j
      dsimp [r]
      split
      · exact Int.le_refl 0
      · rename_i h
        by_cases hj : s j < 0
        · exact False.elim (h (unique_negative x e f ae off hj hi))
        · omega
    · cases i <;> simp [r] <;> omega
    · intro v
      rw [off v]
      simp only [r, unit, Int.add_mul, Int.neg_mul, Int.mul_sub, Int.mul_add]
      split <;> simp_all only [Int.mul_zero, Int.mul_one] <;> omega

end FourSeeds
