import NWSeedSplit
import NWHybridWords

namespace Pilot

def oneHot : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, 0 => true :: List.replicate w false
  | w+1, p+1 => false :: oneHot w p

theorem oneHotLength (w p : Nat) : (oneHot w p).length = w := by
  induction w generalizing p with
  | zero => rfl
  | succ w ih =>
    cases p <;> simp [oneHot, ih]

theorem oneHotMarked (w p : Nat) (h : p < w) : marked (oneHot w p) = 1 := by
  induction w generalizing p with
  | zero => omega
  | succ w ih =>
    cases p with
    | zero => simp [oneHot, marked]
    | succ p =>
      have hp : p < w := by omega
      change marked (false :: oneHot w p) = 1
      simpa [marked] using ih p hp

theorem oneHotProjection (w p : Nat) (xs : List Bool) (hw : xs.length = w) (hp : p < w) :
    (splitMasked (oneHot w p) xs).1 = [xs.getD p false] := by
  induction w generalizing p xs with
  | zero => omega
  | succ w ih =>
    cases xs with
    | nil => simp at hw
    | cons x xs =>
      have h : xs.length = w := by simpa using hw
      cases p with
      | zero => simp [oneHot, splitMasked, splitAllFalse w xs h]
      | succ p =>
        change (splitMasked (oneHot w p) xs).1 = [xs.getD p false]
        exact ih p xs h (by omega)

def gridMask (w : Nat) (cols : List Nat) : List Bool :=
  cols.flatMap (oneHot w)

def rowProjection (w : Nat) : List Nat → List Bool → List Bool
  | [], _ => []
  | p :: ps, xs => xs.getD p false :: rowProjection w ps (xs.drop w)

theorem gridMaskLength (w : Nat) (cols : List Nat) :
    (gridMask w cols).length = cols.length * w := by
  induction cols with
  | nil => simp [gridMask]
  | cons p ps ih =>
    simp only [gridMask, List.flatMap_cons, List.length_append, oneHotLength, List.length_cons] at *
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem gridArity (w : Nat) (cols : List Nat) (valid : ∀ p ∈ cols, p < w) :
    marked (gridMask w cols) = cols.length := by
  induction cols with
  | nil => rfl
  | cons p ps ih =>
    have h := ih (fun p hp => valid p (List.mem_cons_of_mem _ hp))
    have ht := oneHotMarked w p (valid p (by simp))
    change marked (oneHot w p ++ gridMask w ps) = ps.length+1
    unfold marked at *
    rw [List.countP_append, ht, h, Nat.add_comm]

theorem gridMaskReadsInRowOrder (w : Nat) (cols : List Nat) (xs : List Bool)
    (hlen : xs.length = cols.length * w) (valid : ∀ p ∈ cols, p < w) :
    (splitMasked (gridMask w cols) xs).1 = rowProjection w cols xs := by
  induction cols generalizing xs with
  | nil => cases xs <;> rfl
  | cons p ps ih =>
    have wle : w ≤ xs.length := by
      rw [hlen, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    have front : (xs.take w).length = w := by simp [Nat.min_eq_left wle]
    have tail : (xs.drop w).length = ps.length * w := by
      rw [List.length_drop, hlen, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    change (splitMasked (oneHot w p ++ gridMask w ps) xs).1 =
      xs.getD p false :: rowProjection w ps (xs.drop w)
    conv => lhs; rw [← List.take_append_drop w xs]
    rw [splitMaskAppendLow _ _ _ _ (by rw [front, oneHotLength])]
    dsimp only
    have hp := valid p (by simp)
    rw [oneHotProjection _ _ _ front hp, ih _ tail (fun i hi => valid i (List.mem_cons_of_mem _ hi))]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp, ← List.getD_eq_getElem?_getD]
    rfl

#print axioms gridArity
#print axioms gridMaskReadsInRowOrder

theorem zeroLeftOverlap (w : Nat) (bs : List Bool) :
    marked (List.zipWith (· && ·) (List.replicate w false) bs) = 0 := by
  induction w generalizing bs with
  | zero => rfl
  | succ w ih =>
    cases bs with
    | nil => simp [marked]
    | cons h t =>
      simp only [List.replicate_succ, List.zipWith_cons_cons, Bool.false_and]
      simpa [marked] using ih t

theorem zeroRightOverlap (w : Nat) (bs : List Bool) :
    marked (List.zipWith (· && ·) bs (List.replicate w false)) = 0 := by
  induction w generalizing bs with
  | zero => simp [marked]
  | succ w ih =>
    cases bs with
    | nil => simp [marked]
    | cons h t =>
      simp only [List.replicate_succ, List.zipWith_cons_cons, Bool.and_false]
      simpa [marked] using ih t

theorem oneHotOverlap (w p q : Nat) :
    marked (List.zipWith (· && ·) (oneHot w p) (oneHot w q)) =
      if p=q ∧ p < w then 1 else 0 := by
  induction w generalizing p q with
  | zero => simp [oneHot, marked]
  | succ w ih =>
    cases p <;> cases q
    · simp [oneHot, marked]
    · simp only [oneHot, List.zipWith_cons_cons, Bool.and_false]
      rename_i q
      have h := zeroLeftOverlap w (oneHot w q)
      simpa [marked] using h
    · simp only [oneHot, List.zipWith_cons_cons, Bool.false_and]
      rename_i p
      have h := zeroRightOverlap w (oneHot w p)
      simpa [marked] using h
    · simp only [oneHot, List.zipWith_cons_cons, Bool.false_and, Nat.succ.injEq, Nat.succ_lt_succ_iff]
      simpa [marked] using ih _ _

theorem gridOverlapCountsMatchingRows (w : Nat) (cols other : List Nat)
    (hlen : cols.length = other.length) (valid : ∀ p ∈ cols, p < w) :
    marked (List.zipWith (· && ·) (gridMask w cols) (gridMask w other)) =
      (List.zipWith (· == ·) cols other).countP id := by
  induction cols generalizing other with
  | nil => rfl
  | cons p ps ih =>
    cases other with
    | nil => simp at hlen
    | cons q qs =>
      have tLen : ps.length = qs.length := by simpa using hlen
      have ht := ih qs tLen (fun j hj => valid j (List.mem_cons_of_mem _ hj))
      have hp := valid p (by simp)
      have same : (oneHot w p).length = (oneHot w q).length := by simp [oneHotLength]
      change marked (List.zipWith (· && ·) (oneHot w p ++ gridMask w ps)
        (oneHot w q ++ gridMask w qs)) = _
      rw [List.zipWith_append same]
      have app (a b : List Bool) : marked (a ++ b) = marked a + marked b := List.countP_append
      rw [app, oneHotOverlap, ht, List.zipWith_cons_cons, List.countP_cons]
      by_cases h : p = q
      · subst q; simp [hp, Nat.add_comm]
      · simp [h]

/-- At each step, the extracted bit comes from the current row's physical index. -/
theorem rowProjectionAbsolute (w offset : Nat) (cols : List Nat) (xs : List Bool) :
    rowProjection w cols (xs.drop offset) =
      ((List.range cols.length).zip cols).map (fun p => xs.getD (offset + p.1*w + p.2) false) := by
  induction cols generalizing offset with
  | nil => rfl
  | cons p ps ih =>
    rw [rowProjection, List.drop_drop, ih]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.length_cons,
      List.range_succ_eq_map, List.zip_cons_cons, List.map_cons]
    congr 1
    · simp
    · rw [List.zip_map_left, List.map_map]
      apply List.map_congr_left
      intro q hq
      rcases q with ⟨i,p⟩
      simp only [Function.comp_apply, Prod.map, id_eq, Nat.succ_mul]
      congr 2
      omega

#print axioms gridOverlapCountsMatchingRows
#print axioms rowProjectionAbsolute
end Pilot
