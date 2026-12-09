import NWAddressRoundtrip
import NWOverlap
import NWSharedCircuit

namespace Pilot


-- The list of live input indices in the order in which the lookup reads them.
def liveIndicesFrom : Nat → List Bool → List Nat
  | _, [] => []
  | i, b :: bs => if b then i :: liveIndicesFrom (i+1) bs else liveIndicesFrom (i+1) bs

theorem liveIndicesBounds (mask : List Bool) (start : Nat) :
    ∀ j ∈ liveIndicesFrom start mask, start ≤ j ∧ j < start + mask.length := by
  induction mask generalizing start with
  | nil => simp [liveIndicesFrom]
  | cons b bs ih =>
    intro j hj
    cases b
    · have h := ih (start+1) j (by simpa [liveIndicesFrom] using hj)
      simp only [List.length_cons]; omega
    · simp [liveIndicesFrom] at hj
      rcases hj with rfl | hj
      · simp
      · have h := ih (start+1) j hj
        simp only [List.length_cons]; omega

theorem liveIndicesLength (mask : List Bool) (start : Nat) :
    (liveIndicesFrom start mask).length = marked mask := by
  induction mask generalizing start with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [liveIndicesFrom, ih, marked]

theorem liveIndicesRead (mask x : List Bool) (start : Nat)
    (hx : x.length = mask.length) :
    (liveIndicesFrom start mask).map (fun j => x.getD (j-start) false) =
      (splitMasked mask x).1 := by
  induction mask generalizing x start with
  | nil => rfl
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons hd tl =>
      have htl : tl.length = bs.length := by simpa using hx
      have tail :
          (liveIndicesFrom (start+1) bs).map (fun j => (hd::tl).getD (j-start) false) =
          (splitMasked bs tl).1 := by
        rw [← ih tl (start+1) htl]
        apply List.map_congr_left
        intro j hj
        have h := (liveIndicesBounds bs (start+1) j hj).1
        have diff : j-start = j-(start+1)+1 := by omega
        rw [diff]
        rfl
      cases b <;> simp only [liveIndicesFrom, splitMasked, Bool.false_eq_true, ite_false, ite_true, List.map_cons, Nat.sub_self, List.getD_cons_zero, tail]

def overlapSpec (a b y : List Bool) (truth : List Bool → Bool) : LookupSpec :=
  (liveIndicesFrom 0 (splitMasked a b).1,
   fun z => truth (joinMasked (splitMasked b a).1 z (splitMasked (splitMasked a b).2 y).1))

theorem overlapSpecReads (a b x y : List Bool) (truth : List Bool → Bool)
    (h : b.length = a.length) (hx : x.length = marked a) (hy : y.length = unmarked a) :
    let s := overlapSpec a b y truth
    s.2 (s.1.map (wire x)) = truth (splitMasked b (joinMasked a x y)).1 ∧
    s.1.length = marked (List.zipWith (· && ·) a b) ∧
    (∀ i ∈ s.1, i < x.length) := by
  have hm := (splitMaskedLengths a b h).1
  have read := liveIndicesRead (splitMasked a b).1 x 0 (hx.trans hm.symm)
  constructor
  · simp only [overlapSpec, Nat.sub_zero] at *
    change truth (joinMasked _ ((liveIndicesFrom 0 (splitMasked a b).1).map (fun j => x.getD j false)) _) = _
    rw [read, restrictRecombinedSeed a b x y h hx hy]
  · constructor
    · exact (liveIndicesLength _ _).trans (overlapWordLength a b h)
    · intro i hi
      have hl := (liveIndicesBounds _ 0 i hi).2
      simpa [hm, hx] using hl

#print axioms liveIndicesRead
#print axioms overlapSpecReads

theorem joinWithFixedNoise (mask x fixed : List Bool) (k : Nat)
    (hx : x.length = marked mask)
    (hFixed : fixed.length = unmarked (mask ++ List.replicate k false)) :
    joinMasked (mask ++ List.replicate k false) x fixed =
      joinMasked mask x (fixed.take (unmarked mask)) ++ fixed.drop (unmarked mask) := by
  have hf : fixed.length = unmarked mask + k := by
    revert hFixed
    have hk : (List.replicate k false).countP Bool.not = k := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    intro hFixed
    simpa [unmarked, List.countP_append, hk] using hFixed
  let y := fixed.take (unmarked mask)
  let t := fixed.drop (unmarked mask)
  have hy : y.length = unmarked mask := by simp [y, hf]
  have ht : t.length = k := by simp [t, hf]
  let s := joinMasked mask x y
  have hs := splitJoinMasked mask x y hx hy
  have sp : splitMasked (mask ++ List.replicate k false) (s ++ t) = (x, fixed) := by
    rw [splitMaskAppendLow mask _ s t hs.2, splitAllFalse k t ht]
    change ((splitMasked mask s).1 ++ [], (splitMasked mask s).2 ++ t) = _
    rw [hs.1]
    simp [y,t]
  have sl : (s ++ t).length = (mask ++ List.replicate k false).length := by
    have hsl : s.length = mask.length := hs.2
    simp [hsl, ht]
  have out := joinSplitMasked (mask ++ List.replicate k false) (s ++ t) sl
  rwa [sp] at out

def prefixSpecs (masks : Nat → List Bool) (i : Nat) (y : List Bool)
    (truth : List Bool → Bool) : List LookupSpec :=
  (List.range i).map (fun j => overlapSpec (masks i) (masks j) y truth)

theorem sharedPrefixRealization (masks : Nat → List Bool) (i k : Nat) (x y : List Bool)
    (truth : List Bool → Bool)
    (hx : x.length = marked (masks i)) (hy : y.length = unmarked (masks i))
    (bounds : ∀ j < i, (masks j).length = (masks i).length ∧
      marked (List.zipWith (· && ·) (masks i) (masks j)) ≤ k) :
    let r := emitSharedLookups x.length (prefixSpecs masks i y truth)
    r.1.length ≤ i * (5 * 2^k) ∧
    r.2.map (wire (r.1.foldl runGate x)) =
      (List.range i).map (fun j => truth (splitMasked (masks j) (joinMasked (masks i) x y)).1) := by
  let specs := prefixSpecs masks i y truth
  have per (j : Nat) (hj : j < i) := overlapSpecReads (masks i) (masks j) x y truth (bounds j hj).1 hx hy
  have hcost : ∀ s ∈ specs, s.1.length ≤ k := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    have hji := List.mem_range.mp hj
    rw [(per j hji).2.1]
    exact (bounds j hji).2
  have hlive : ∀ s ∈ specs, ∀ b ∈ s.1, b < x.length := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact (per j (List.mem_range.mp hj)).2.2
  constructor
  · have hc := sharedLookupCost specs x.length k hcost
    simpa [specs,prefixSpecs] using hc
  · rw [(sharedLookupCorrect specs x hlive).2]
    simp only [specs, prefixSpecs, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact (per j (List.mem_range.mp hj)).1

#print axioms joinWithFixedNoise
#print axioms sharedPrefixRealization
end Pilot
