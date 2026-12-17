import Init

/- A relation on ordered literals represents all permutations of each
   clause. Positive and negative are the two Boolean signs. X contains
   all variables off the ring, including any unset selectors. -/
namespace SignedDecoder

abbrev Lit (I X : Type) := (I ⊕ X) × Bool
variable {I X Y : Type}

def opp (x : Lit I X) : Lit I X := (x.1, !x.2)
def pos (X : Type) (i : I) : Lit I X := (.inl i, true)
def ext (I : Type) (x : X) : Lit I X := (.inr x, true)

structure Ring (I : Type) where
  loose : I → I → I → Prop
  paired : I → I → I → Prop
  cover : ∀ i, ∃ j k, loose i j k
  separate : ∀ i j k, loose i j k → ¬paired i j k
  p : I
  q : I
  allowed : I → I → Prop

structure Data (R : Ring I) (X : Type) where
  core : X × Bool → X × Bool → X × Bool → Prop
  closed : ∀ a b c x y z, core (a,x) (b,y) (c,z) →
    core (a,!x) (b,!y) (c,!z)
  contact : I → I → X → Prop
  tag : ∃ a, contact R.p R.q a
  shape : ∀ i j a, contact i j a → R.allowed i j
  bin : I → I → Bool → Prop
  read : I → Bool → Prop
  observed : ∀ i t, read i t ↔ ∃ j, bin i j (!t)

variable {R : Ring I}

def positive (_D : Data R X) (x y z : Lit I X) : Prop :=
  match x.1, y.1, z.1 with
  | .inl i, .inl j, .inl k => R.loose i j k ∧ x.2 = true ∧ y.2 = true ∧ z.2 = true
  | _, _, _ => False

def paired (D : Data R X) (x y z : Lit I X) : Prop :=
  match x.1, y.1, z.1 with
  | .inl i, .inl j, .inl k => R.paired i j k ∧ x.2 = y.2 ∧ y.2 = z.2
  | .inl i, .inl j, .inr a => D.contact i j a ∧ x.2 = y.2 ∧ y.2 = z.2
  | .inl i, .inr a, .inl j => D.contact i j a ∧ x.2 = y.2 ∧ y.2 = z.2
  | .inr a, .inl i, .inl j => D.contact i j a ∧ x.2 = y.2 ∧ y.2 = z.2
  | .inr a, .inr b, .inr c => D.core (a,x.2) (b,y.2) (c,z.2)
  | _, _, _ => False

def tern (D : Data R X) (x y z : Lit I X) := positive D x y z ∨ paired D x y z

def binary (D : Data R X) (x y : Lit I X) : Prop :=
  match x.1, y.1 with
  | .inl i, .inl j => D.bin i j x.2 ∧ x.2 = y.2
  | _, _ => False

def alone (D : Data R X) (x y z : Lit I X) :=
  tern D x y z ∧ ¬tern D (opp x) (opp y) (opp z)

theorem close_pair (D : Data R X) (x y z : Lit I X) (h : paired D x y z) :
    paired D (opp x) (opp y) (opp z) := by
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  obtain ⟨c,w⟩ := z
  cases a <;> cases b <;> cases c <;> simp [paired, opp] at h ⊢
  all_goals first | exact h | exact D.closed _ _ _ _ _ _ h

theorem single (D : Data R X) (i j k : I) :
    alone D (pos X i) (pos X j) (pos X k) ↔ R.loose i j k := by
  simp [alone, tern, positive, paired, opp, pos]
  constructor
  · rintro ⟨h,hn⟩
    exact h.resolve_right hn
  · intro h
    exact ⟨Or.inl h,R.separate i j k h⟩

theorem single_first (D : Data R X) (x y z : Lit I X) (h : alone D x y z) :
    ∃ i, x = pos X i := by
  have hp := h.1.resolve_right (fun e => h.2 (.inr (close_pair D x y z e)))
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  obtain ⟨c,w⟩ := z
  cases a <;> cases b <;> cases c <;> simp [positive] at hp
  exact ⟨_, Prod.ext rfl hp.2.1⟩

structure Match (D : Data R X) (E : Data R Y) where
  send : Lit I X → Lit I Y
  inj : ∀ x y, send x = send y → x = y
  onto : ∀ y, ∃ x, send x = y
  signs : ∀ x, send (opp x) = opp (send x)
  threes : ∀ x y z, tern D x y z ↔ tern E (send x) (send y) (send z)
  twos : ∀ x y, binary D x y ↔ binary E (send x) (send y)

variable {D : Data R X} {E : Data R Y}

theorem alone_map (M : Match D E) (x y z : Lit I X) :
    alone D x y z ↔ alone E (M.send x) (M.send y) (M.send z) := by
  unfold alone
  rw [M.threes, M.threes (opp x), M.signs, M.signs, M.signs]

theorem ring_image (M : Match D E) (i : I) : ∃ w, M.send (pos X i) = pos Y w := by
  obtain ⟨j,k,h⟩ := R.cover i
  exact single_first E _ _ _ ((alone_map M _ _ _).mp ((single D i j k).mpr h))

theorem ring_preimage (M : Match D E) (w : I) : ∃ i, M.send (pos X i) = pos Y w := by
  obtain ⟨j,k,h⟩ := R.cover w
  obtain ⟨x,hx⟩ := M.onto (pos Y w)
  obtain ⟨y,hy⟩ := M.onto (pos Y j)
  obtain ⟨z,hz⟩ := M.onto (pos Y k)
  have he := (single E w j k).mpr h
  rw [← hx, ← hy, ← hz, ← alone_map] at he
  obtain ⟨i,rfl⟩ := single_first D _ _ _ he
  exact ⟨i,hx⟩

theorem outside_map (M : Match D E) (x : X) :
    ∃ y : Y, ∃ b : Bool, M.send (ext I x) = (.inr y, b) := by
  obtain ⟨a,b,ha⟩ : ∃ a b, M.send (ext I x) = (a,b) :=
    ⟨_,_,rfl⟩
  cases a with
  | inr y => exact ⟨y,b,ha⟩
  | inl i =>
    obtain ⟨j,hj⟩ := ring_preimage M i
    cases b
    · have h : M.send (ext I x) = M.send (opp (pos X j)) := by
        rw [M.signs, hj, ha]
        rfl
      have hh := M.inj _ _ h
      cases hh
    · have hh := M.inj _ _ (ha.trans hj.symm)
      cases hh

theorem negative_triple (D : Data R X) (i j k : I) :
    tern D (opp (pos X i)) (opp (pos X j)) (opp (pos X k)) ↔ R.paired i j k := by
  simp [tern, positive, paired, opp, pos]

def visible (X : Type) (i : I) (t : Bool) : Lit I X := (.inl i, !t)

theorem at_binary (D : Data R X) (i : I) (t : Bool) :
    D.read i t ↔ ∃ z, binary D (visible X i t) z := by
  rw [D.observed]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨visible X j t,h,rfl⟩
  · rintro ⟨⟨a,b⟩,h⟩
    cases a with
    | inl j => exact ⟨j,h.1⟩
    | inr => exact False.elim h

theorem read_map (M : Match D E) {i j : I} (h : M.send (pos X i) = pos Y j) (t : Bool) :
    D.read i t ↔ E.read j t := by
  have ht : M.send (visible X i t) = visible Y j t := by
    cases t
    · exact h
    · exact (M.signs _).trans (congrArg opp h)
  rw [at_binary, at_binary, ← ht]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨M.send z,(M.twos _ _).mp hz⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := M.onto z
    exact ⟨x,(M.twos _ _).mpr hz⟩

/-- All the decoder hypotheses in relational form, including both
    directions of incidence for *each* of the two assigned bits. -/
theorem lift_map (M : Match D E) :
    ∃ f : I → I, (∀ i, M.send (pos X i) = pos Y (f i)) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∀ i j k, R.loose i j k ↔ R.loose (f i) (f j) (f k)) ∧
      (∀ i j k, R.paired i j k ↔ R.paired (f i) (f j) (f k)) ∧
      R.allowed (f R.p) (f R.q) ∧
      ∀ i t, D.read i t ↔ E.read (f i) t := by
  let f (i : I) := Classical.choose (ring_image M i)
  have he (i : I) : M.send (pos X i) = pos Y (f i) :=
    Classical.choose_spec (ring_image M i)
  refine ⟨f,he,?_,?_,?_,?_,fun i => read_map M (he i)⟩
  · intro i j h
    have e : pos X i = pos X j := M.inj _ _ (by rw [he, he, h])
    exact Sum.inl.inj (congrArg Prod.fst e)
  · intro i j k
    rw [← single D, ← single E, alone_map M, he, he, he]
  · intro i j k
    rw [← negative_triple D, ← negative_triple E, M.threes, M.signs, M.signs, M.signs,
      he, he, he]
  · obtain ⟨x,hx⟩ := D.tag
    obtain ⟨y,b,hy⟩ := outside_map M x
    have h : tern D (pos X R.p) (pos X R.q) (ext I x) := Or.inr ⟨hx,rfl,rfl⟩
    rw [M.threes, he, he, hy] at h
    exact E.shape _ _ y (h.resolve_left (fun h => h)).1

end SignedDecoder

namespace SignedDecoder.Family

abbrev Cell (n : Nat) := Fin (16*n)
abbrev History (n : Nat) := Fin n → Option Bool
variable {n : Nat}

def step (i j : Cell n) (d : Nat) : Prop :=
  j.val = i.val + d ∨ j.val + 16*n = i.val + d

def inside (x a b c : Cell n) : Prop := x = a ∨ x = b ∨ x = c

def same (x y z a b c : Cell n) : Prop :=
  inside x a b c ∧ inside y a b c ∧ inside z a b c ∧
  inside a x y z ∧ inside b x y z ∧ inside c x y z

def triple (u v : Nat) (x y z : Cell n) : Prop :=
  ∃ a b c, step a b u ∧ step a c v ∧ same x y z a b c

theorem no_short (hn : 5 ≤ n) {a b c x y : Cell n} {u v d : Nat}
    (hu : 2 ≤ u) (hv : u+2 ≤ v) (hs : v ≤ 6)
    (hb : step a b u) (hc : step a c v)
    (hx : inside x a b c) (hy : inside y a b c)
    (hd : 0 < d) (lt : d < u) (lt' : u+d < v) : ¬step x y d := by
  unfold step at *
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega

theorem disjoint (hn : 5 ≤ n) (x y z : Cell n) :
    triple 3 6 x y z → ¬triple 2 5 x y z := by
  rintro ⟨a,b,c,hb,hc,s⟩ ⟨i,j,k,hj,_,r⟩
  have sub : ∀ t, inside t x y z → inside t a b c := by
    intro t ht
    rcases ht with rfl | rfl | rfl
    · exact s.1
    · exact s.2.1
    · exact s.2.2.1
  exact no_short hn (d := 2) (by decide) (by decide) (by decide) hb hc
    (sub i r.2.2.2.1) (sub j r.2.2.2.2.1) (by decide) (by decide) (by decide) hj

theorem cover (i : Cell n) : ∃ j k, triple 3 6 i j k := by
  have next (d : Nat) (hd : d ≤ 6) : ∃ j, step i j d := by
    by_cases h : i.val+d < 16*n
    · exact ⟨⟨i.val+d,h⟩,Or.inl rfl⟩
    · exact ⟨⟨i.val+d-16*n,by omega⟩,Or.inr (by simp; omega)⟩
  obtain ⟨j,hj⟩ := next 3 (by decide)
  obtain ⟨k,hk⟩ := next 6 (by decide)
  exact ⟨j,k,i,j,k,hj,hk,by simp [same,inside]⟩

def zero (hn : 5 ≤ n) : Cell n := ⟨0,by omega⟩
def three (hn : 5 ≤ n) : Cell n := ⟨3,by omega⟩

def structureOf (hn : 5 ≤ n) : Ring (Cell n) where
  loose := triple 3 6
  paired := triple 2 5
  cover := cover
  separate := disjoint hn
  p := zero hn
  q := three hn
  allowed := fun i j =>
    (i = zero hn ∧ j = three hn) ∨ (i = three hn ∧ j = zero hn) ∨
    step i j 1 ∨ step j i 1

def observes (h : History n) (x : Cell n) (t : Bool) : Prop :=
  ∃ k : Fin n, k.val = x.val / 16 ∧ h k = some t

def contact (k : Fin n) (r : Fin 8) (x y : Cell n) : Prop :=
  let u := 16*k.val + 2*r.val
  (x.val = u ∧ y.val = u+1) ∨ (x.val = u+1 ∧ y.val = u)

def bins (h : History n) (x y : Cell n) (s : Bool) : Prop :=
  ∃ k r, contact k r x y ∧ h k = some (!s)

/-- The signed binary at either position of a consecutive pair
    records the opposite literal to the assigned selector value. -/
theorem incidence (h : History n) (x : Cell n) (t : Bool) :
    observes h x t ↔ ∃ y, bins h x y (!t) := by
  constructor
  · rintro ⟨k,hk,ht⟩
    let r : Fin 8 := ⟨(x.val % 16) / 2,by omega⟩
    let u := 16*k.val + 2*r.val
    have split : x.val = u ∨ x.val = u+1 := by
      unfold u r
      simp only
      omega
    rcases split with he | ho
    · refine ⟨⟨u+1,by unfold u; omega⟩,k,r,Or.inl ⟨he,rfl⟩,by simpa using ht⟩
    · refine ⟨⟨u,by omega⟩,k,r,Or.inr ⟨ho,rfl⟩,by simpa using ht⟩
  · rintro ⟨y,k,r,hc,he⟩
    simp only [contact] at hc
    exact ⟨k,by omega,by simpa using he⟩

/-- The remaining outside alphabet may be different on the two sides.
    Only unset selectors consult the selector map. No injectivity,
    degree bound or connectivity assumption on that map is needed. -/
structure Outside (n : Nat) (X : Type) where
  core : X × Bool → X × Bool → X × Bool → Prop
  closed : ∀ a b c x y z, core (a,x) (b,y) (c,z) →
    core (a,!x) (b,!y) (c,!z)
  tag : X
  selector : Fin n → X

variable {X Y : Type}

def joins (hn : 5 ≤ n) (A : Outside n X) (h : History n) (i j : Cell n) (a : X) :=
  (a = A.tag ∧ ((i = zero hn ∧ j = three hn) ∨ (i = three hn ∧ j = zero hn))) ∨
    ∃ k r, a = A.selector k ∧ h k = none ∧ contact k r i j

def residual (hn : 5 ≤ n) (A : Outside n X) (h : History n) : Data (structureOf hn) X where
  core := A.core
  closed := A.closed
  contact := joins hn A h
  tag := ⟨A.tag,Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
  shape := by
    intro i j a ha
    rcases ha with ⟨_,hij | hji⟩ | ⟨k,r,_,_,hp⟩
    · exact Or.inl hij
    · exact Or.inr (Or.inl hji)
    · apply Or.inr
      apply Or.inr
      simp only [contact] at hp
      unfold step
      omega
  bin := bins h
  read := observes h
  observed := incidence h

/-- Instantiation on the 16n positions. Fin indices are the canonical
    representatives of residues. The relation triple records equality
    of supports, independent of the order of the three literals. -/
theorem concrete (hn : 5 ≤ n) (A : Outside n X) (B : Outside n Y)
    (h g : History n) (M : Match (residual hn A h) (residual hn B g)) :
    ∃ f : Cell n → Cell n,
      (∀ i, M.send (pos X i) = pos Y (f i)) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∀ i j k, triple 3 6 i j k ↔ triple 3 6 (f i) (f j) (f k)) ∧
      (∀ i j k, triple 2 5 i j k ↔ triple 2 5 (f i) (f j) (f k)) ∧
      (let a := f (zero hn)
       let b := f (three hn)
       (a = zero hn ∧ b = three hn) ∨ (a = three hn ∧ b = zero hn) ∨
         step a b 1 ∨ step b a 1) ∧
      ∀ i t, observes h i t ↔ observes g (f i) t :=
  lift_map M

end SignedDecoder.Family
