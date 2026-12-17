import Init

/- A reversal of one path may exchange edges of the two rims.
   The words record actual vertex charges, with the forced pending
   endpoint already substituted. Choices toggle the free positions. -/
namespace Exchange

abbrev Word (α : Type) := α → Bool

variable {α : Type} (r : α → α)

def rev (p : Word α) : Word α := fun x => p (r x)

def One (p q : Word α) : Prop :=
  ∃ i, ∀ x, p x ≠ q x ↔ x = i

theorem identify {a b c : Bool} (h : a ≠ b ↔ a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Two alignments with a single defect force a palindrome on one path. -/
theorem one_palindrome (hr : ∀ i, r (r i) = i) {p q : Word α}
    (h : One p q) (h' : One p (rev r q)) : p = rev r p ∨ q = rev r q := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  by_cases same : i = j
  · subst j
    right
    funext x
    exact identify ((hi x).trans (hj x).symm)
  left
  have mismatch : q i ≠ q (r i) := by
    intro he
    apply same
    apply (hj i).mp
    unfold rev
    rw [← he]
    exact (hi i).mpr rfl
  have where_j : r i = j := by
    apply Classical.byContradiction
    intro hn
    have ri : r i ≠ i := fun e => mismatch (by rw [e])
    have e : q (r i) = q i := by
      have hh := identify ((hi (r i)).trans
        ((show r i = i ↔ r i = j from ⟨fun h => False.elim (ri h), fun h => False.elim (hn h)⟩).trans (hj (r i)).symm))
      simpa only [rev, hr] using hh
    exact mismatch e.symm
  funext x
  have link : r x = i ↔ x = j := by
    rw [← where_j]
    constructor
    · intro he
      simpa only [hr] using congrArg r he
    · intro he
      rw [he, hr]
  have e : p x ≠ q (r x) ↔ p (r x) ≠ q (r x) :=
    (hj x).trans (link.symm.trans (hi (r x)).symm)
  exact identify (a := q (r x)) (b := p x) (c := p (r x))
    (ne_comm.trans (e.trans ne_comm))

def toggle (p z : Word α) : Word α := fun x => p x ^^ z x

def free (mask z : Word α) : Prop := ∀ x, z x = true → mask x = true

/-- T is any test on completed types. In the application it asks for
    membership in a fixed dihedral orbit of the concatenated cycle. -/
def obtainable (mask : Word α) (T : Word α → Word α → Prop) (p q : Word α) : Prop :=
  ∃ z, free mask z ∧ T (toggle p z) (toggle q z)

theorem exchange (hr : ∀ i, r (r i) = i) {p q mask : Word α}
    (h : One p q) (h' : One p (rev r q)) (hm : mask = rev r mask)
    (T : Word α → Word α → Prop) (ht : ∀ a b, T a b → T (rev r a) (rev r b)) :
    obtainable mask T p q ↔ obtainable mask T p (rev r q) := by
  have fr (z : Word α) (hz : free mask z) : free mask (rev r z) := by
    intro x hzx
    have e : mask x = mask (r x) := congrFun hm x
    exact e.trans (hz (r x) hzx)
  have rr (x : Word α) : rev r (rev r x) = x := by
    funext j
    simp only [rev, hr]
  have dist (u z : Word α) : rev r (toggle u z) = toggle (rev r u) (rev r z) := rfl
  rcases one_palindrome r hr h h' with hp | hq
  · constructor
    · rintro ⟨z,hz,hT⟩
      refine ⟨rev r z, fr z hz, ?_⟩
      simpa only [dist, ← hp] using ht _ _ hT
    · rintro ⟨z,hz,hT⟩
      refine ⟨rev r z, fr z hz, ?_⟩
      simpa only [dist, ← hp, rr] using ht _ _ hT
  · rw [← hq]

end Exchange
