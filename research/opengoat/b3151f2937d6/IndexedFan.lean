import Init

/- A block contains the six clauses excluding mixed assignments on
   each fan triple 0,i,i+1. The remaining triples carry single clauses.
   The final theorem reconstructs every name, sign and index bit. -/
namespace IndexedFan

def triple (i x : Nat) := x = 0 ∨ x = i ∨ x = i+1
def link (m i : Nat) := 1 ≤ i ∧ i < m
def slot (m i : Nat) := 2 ≤ i ∧ i < m
def image (f : Nat → Nat) (i j : Nat) :=
  ∀ x, triple i x → triple j (f x)

def equalFan (m : Nat) (w : Nat → Bool) : Prop :=
  ∀ i, link m i → w 0 = w i ∧ w 0 = w (i+1)

theorem uniform {m : Nat} (size : 4 ≤ m) {w : Nat → Bool}
    (h : equalFan m w) (x : Nat) (inBlock : x ≤ m) : w x = w 0 := by
  by_cases a : x = 0
  · rw [a]
  by_cases b : x < m
  · exact (h x ⟨by omega,b⟩).1.symm
  have f := (h (x-1) ⟨by omega,by omega⟩).2.symm
  rwa [show x-1+1 = x by omega] at f

def distinct (m : Nat) (f : Nat → Nat) :=
  ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j

/-- All six-clause supports meet only at the hub. -/
theorem hub {m : Nat} (size : 4 ≤ m) {f : Nat → Nat}
    (onto : ∀ j, link m j → ∃ i, link m i ∧ image f i j) :
    f 0 = 0 := by
  obtain ⟨i,_,a⟩ := onto 1 ⟨by decide,by omega⟩
  obtain ⟨k,_,b⟩ := onto 3 ⟨by decide,by omega⟩
  have s := a 0 (Or.inl rfl)
  have t := b 0 (Or.inl rfl)
  unfold triple at s t
  omega

theorem path_fixed {m : Nat} {f : Nat → Nat}
    (inj : distinct m f) (zero : f 0 = 0) (one : f 1 = 1)
    (edges : ∀ i, link m i → ∃ j, link m j ∧ image f i j) :
    ∀ x, x ≤ m → f x = x := by
  have pair (x : Nat) (small : x+1 ≤ m) : f x = x ∧ f (x+1) = x+1 := by
    induction x with
    | zero => exact ⟨zero,one⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨j,_,e⟩ := edges (i+1) ⟨by omega,small⟩
      have l := e (i+1) (Or.inr (Or.inl rfl))
      have r := e (i+1+1) (Or.inr (Or.inr rfl))
      have n0 : f (i+1+1) ≠ f 0 := fun h =>
        (show i+1+1 ≠ 0 by omega) (inj _ _ small (by omega) h)
      have n1 : f (i+1+1) ≠ f i := fun h =>
        (show i+1+1 ≠ i by omega) (inj _ _ small (by omega) h)
      have n2 : f (i+1+1) ≠ f (i+1) := fun h =>
        (show i+1+1 ≠ i+1 by omega) (inj _ _ small (by omega) h)
      unfold triple at l r
      exact ⟨b,by omega⟩
  intro x hx
  cases x with
  | zero => exact zero
  | succ i => exact (pair i hx).2

/-- Two positive literals on an unordered pair. Index 0 is mandatory.
    Indices 2 through m−1 encode the identifier. -/
def positives (m : Nat) (code : Nat → Prop) (x y : Nat) :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
  (x = 1 ∧ slot m y ∧ code y) ∨ (y = 1 ∧ slot m x ∧ code x)

def singleton (m : Nat) (code : Nat → Prop)
    (x y z : Nat) (sx sy sz : Bool) :=
  (sx = false ∧ sy = false ∧ sz = true ∧ z = m ∧ positives m code x y) ∨
  (sx = false ∧ sy = true ∧ sz = false ∧ y = m ∧ positives m code x z) ∨
  (sx = true ∧ sy = false ∧ sz = false ∧ x = m ∧ positives m code y z)

/-- A signed map of the full supports transports the all-zero model
    to a constant word. Write flip for this image. For each singleton
    the first two source literals are positive, the last is negative. -/
theorem rigid {m : Nat} (size : 4 ≤ m)
    (f : Nat → Nat) (flip : Nat → Bool) (a b : Nat → Prop)
    (inj : distinct m f)
    (edges : ∀ i, link m i → ∃ j, link m j ∧ image f i j)
    (onto : ∀ j, link m j → ∃ i, link m i ∧ image f i j)
    (model : equalFan m flip)
    (single : ∀ x y, x ≤ m → y ≤ m →
      (positives m a x y ↔
       singleton m b (f x) (f y) (f m) (flip x) (flip y) (!(flip m)))) :
    (∀ i, i ≤ m → f i = i ∧ flip i = false) ∧
    ∀ i, slot m i → (a i ↔ b i) := by
  have z := hub size onto
  have h := (single 0 1 (by omega) (by omega)).mp (Or.inl ⟨rfl,rfl⟩)
  have con := uniform size model
  rw [z, con 1 (by omega), con m (by omega)] at h
  have no : flip 0 = false := by
    cases t : flip 0 with
    | false => rfl
    | true => simp [singleton,t] at h
  have one : f 1 = 1 := by
    simp [singleton, positives, slot, no] at h
    omega
  have fixed := path_fixed inj z one edges
  have all (i) (hi : i ≤ m) : flip i = false := (con i hi).trans no
  refine ⟨fun i hi => ⟨fixed i hi, all i hi⟩,?_⟩
  intro i hi
  have lt : i ≤ m := Nat.le_of_lt hi.2
  have nz : i ≠ 0 := by unfold slot at hi; omega
  have g := single 1 i (by omega) lt
  rw [one, fixed i lt, fixed m (by omega), all 1 (by omega),
      all i lt, all m (by omega)] at g
  simpa [positives, singleton, hi, nz, show ¬ slot m 1 from by unfold slot; omega] using g

end IndexedFan
