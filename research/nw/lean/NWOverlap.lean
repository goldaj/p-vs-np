import NWSeedSplit

namespace Pilot

/-- After fixing the outside of A, a second observation B only reads the
coordinates in the intersection from the remaining independent word. The
middle mask on B says where those surviving bits go, preserving their order. -/
theorem restrictRecombinedSeed (a b x y : List Bool)
    (h : b.length = a.length) (hx : x.length = marked a) (hy : y.length = unmarked a) :
    (splitMasked b (joinMasked a x y)).1 =
      joinMasked (splitMasked b a).1
        (splitMasked (splitMasked a b).1 x).1
        (splitMasked (splitMasked a b).2 y).1 := by
  induction a generalizing b x y with
  | nil =>
    cases b with
    | nil => rfl
    | cons c bs => simp at h
  | cons c as ih =>
    cases b with
    | nil => simp at h
    | cons d bs =>
      have h' : bs.length = as.length := by simpa using h
      cases c with
      | false =>
        cases y with
        | nil => simp [unmarked] at hy
        | cons e ys =>
          have hy' : ys.length = unmarked as := by simpa [unmarked] using hy
          have hx' : x.length = marked as := by simpa [marked] using hx
          have z := ih bs x ys h' hx' hy'
          cases d <;> simp [splitMasked, joinMasked, z]
      | true =>
        cases x with
        | nil => simp [marked] at hx
        | cons e xs =>
          have hx' : xs.length = marked as := by simpa [marked] using hx
          have hy' : y.length = unmarked as := by simpa [unmarked] using hy
          have z := ih bs xs y h' hx' hy'
          cases d <;> simp [splitMasked, joinMasked, z]

theorem overlapWordLength (a b : List Bool) (h : b.length = a.length) :
    marked (splitMasked a b).1 = marked (List.zipWith (· && ·) a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons c as ih =>
    cases b with
    | nil => simp at h
    | cons d bs =>
      have h' : bs.length = as.length := by simpa using h
      have z := ih bs h'
      cases c <;> cases d <;> simpa [splitMasked, marked] using z

theorem fixedOutsideResponseFactors (a b y : List Bool) (f : List Bool → Bool)
    (h : b.length = a.length) (hy : y.length = unmarked a) :
    ∃ lookup : List Bool → Bool,
      ∀ x, x.length = marked a →
        f (splitMasked b (joinMasked a x y)).1 = lookup (splitMasked (splitMasked a b).1 x).1 := by
  refine ⟨fun z => f (joinMasked (splitMasked b a).1 z (splitMasked (splitMasked a b).2 y).1), ?_⟩
  intro x hx
  rw [restrictRecombinedSeed a b x y h hx hy]

theorem lookupArityExactlyIntersection (a b x : List Bool)
    (h : b.length = a.length) (hx : x.length = marked a) :
    ((splitMasked (splitMasked a b).1 x).1).length = marked (List.zipWith (· && ·) a b) := by
  have maskLength := (splitMaskedLengths a b h).1
  have v := (splitMaskedLengths (splitMasked a b).1 x (hx.trans maskLength.symm)).1
  exact v.trans (overlapWordLength a b h)

#print axioms fixedOutsideResponseFactors
#print axioms lookupArityExactlyIntersection
end Pilot
