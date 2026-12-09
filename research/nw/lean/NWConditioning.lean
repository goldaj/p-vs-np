import NWPredictionBit
import NWSeedSplit
import NWHybridTelescoping

namespace Pilot

theorem totalAppend {α : Type} (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih]; omega

theorem totalMap {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem totalCartesian {α β : Type} (xs : List α) (ys : List β) (f : α × β → Int) :
    total (cartesian xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cartesian, List.flatMap_cons, totalAppend, totalMap, total] at *
    rw [ih]

theorem totalAdd {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

theorem totalCommute {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [total] at ih ⊢; exact ih
  | cons x xs ih =>
    simp only [total]
    rw [totalAdd, ih]

theorem totalScoreAsCount {α : Type} (xs : List α) (f : α → Bool) :
    total xs (fun x => scoreBit (f x)) = Int.ofNat (xs.countP f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.countP_cons]
    rw [ih]
    cases f x <;> simp [scoreBit, Int.add_comm]

theorem averageCloseStep {α β : Type} (xs : List α) (ys : List β)
    (truth : α → Bool) (d0 d1 : α → β → Bool) :
    total (cartesian xs ys) (fun p => acceptGap (truth p.1) (d0 p.1 p.2) (d1 p.1 p.2)) =
    total ys (fun y => total xs (fun x => acceptGap (truth x) (d0 x y) (d1 x y))) := by
  rw [totalCartesian]
  exact totalCommute xs ys _

/- One sample per branch at the hybrid step. The signed doubled count
   avoids fractions and keeps the candidate's hardwired bits independent of x. -/
theorem fixHybridResponse {α β : Type} (xs : List α) (ys : List β)
    (truth : α → Bool) (d0 d1 : α → β → Bool) (cap : Int)
    (gap : Int.ofNat ys.length * cap <
      total (cartesian xs ys) (fun p => acceptGap (truth p.1) (d0 p.1 p.2) (d1 p.1 p.2))) :
    ∃ y ∈ ys, ∃ tie : Bool, Int.ofNat xs.length + cap <
      2 * total xs (fun x => scoreBit (predictBit tie (d0 x y) (d1 x y) == truth x)) := by
  rw [averageCloseStep] at gap
  obtain ⟨y, hy, signal⟩ := fixConditioning ys _ cap gap
  obtain ⟨tie, ht⟩ := fixTieBit xs truth (fun x => d0 x y) (fun x => d1 x y)
  exact ⟨y, hy, tie, by omega⟩

theorem totalGapAsCounts {α : Type} (xs : List α) (t d0 d1 : α → Bool) :
    total xs (fun x => acceptGap (t x) (d0 x) (d1 x)) =
    2 * Int.ofNat (xs.countP (fun x => if t x then d1 x else d0 x)) -
      Int.ofNat (xs.countP d0) - Int.ofNat (xs.countP d1) := by
  rw [← totalScoreAsCount, ← totalScoreAsCount, ← totalScoreAsCount]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, acceptGap] at *
    omega

theorem numericHybridGap (mask : List Bool) (truth : List Bool → Bool)
    (d0 d1 : List Bool → Bool) :
    let samples := cartesian (allSeeds (marked mask)) (allSeeds (unmarked mask))
    let num := numericSeeds mask.length
    total samples (fun p => acceptGap (truth p.1)
        (d0 (joinMasked mask p.1 p.2)) (d1 (joinMasked mask p.1 p.2))) =
      2 * Int.ofNat (num.countP (fun s => if truth (splitMasked mask s).1 then d1 s else d0 s)) -
        Int.ofNat (num.countP d0) - Int.ofNat (num.countP d1) := by
  dsimp only
  rw [totalGapAsCounts, countForNumericHubSeeds, countForNumericHubSeeds]
  congr 2
  congr 1
  rw [← countForNumericHubSeeds mask]
  apply congrArg Int.ofNat
  apply List.countP_congr
  intro p hp
  obtain ⟨hl, hr⟩ := (memCartesian _ _ p).1 hp
  have he := (splitJoinMasked mask p.1 p.2 ((memAllSeeds _ _).1 hl) ((memAllSeeds _ _).1 hr)).1
  simp only [he]

theorem totalScale {α : Type} (xs : List α) (f : α → Int) (q : Int) :
    total xs (fun x => q * f x) = q * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Int.mul_add]

theorem fixStrongPredictorOriented {α β : Type} (xs : List α) (ys : List β)
    (truth : α → Bool) (d0 d1 : α → β → Bool) (q : Int) (hq : 0 ≤ q)
    (gap : Int.ofNat ys.length * (2 * Int.ofNat xs.length) <
      q * total (cartesian xs ys) (fun p => acceptGap (truth p.1) (d0 p.1 p.2) (d1 p.1 p.2))) :
    ∃ y ∈ ys, ∃ tie : Bool, (q + 2) * Int.ofNat xs.length <
      q * (2 * total xs (fun x => scoreBit (predictBit tie (d0 x y) (d1 x y) == truth x))) := by
  rw [averageCloseStep, ← totalScale] at gap
  obtain ⟨y, hy, signal⟩ := fixConditioning ys _ _ gap
  obtain ⟨tie, ht⟩ := fixTieBit xs truth (fun x => d0 x y) (fun x => d1 x y)
  have scaled := Int.mul_le_mul_of_nonneg_left ht hq
  rw [Int.mul_add] at scaled
  refine ⟨y, hy, tie, ?_⟩
  rw [Int.add_mul]
  omega

theorem fixStrongPredictor {α β : Type} (xs : List α) (ys : List β)
    (truth : α → Bool) (d0 d1 : α → β → Bool) (q : Int) (hq : 0 ≤ q)
    (gap : let v := q * total (cartesian xs ys)
                (fun p => acceptGap (truth p.1) (d0 p.1 p.2) (d1 p.1 p.2))
           let b := Int.ofNat ys.length * (2 * Int.ofNat xs.length)
           b < v ∨ b < -v) :
    ∃ y ∈ ys, ∃ flip tie : Bool, (q + 2) * Int.ofNat xs.length <
      q * (2 * total xs (fun x => scoreBit
        (predictBit tie (if flip then !(d0 x y) else d0 x y)
                        (if flip then !(d1 x y) else d1 x y) == truth x))) := by
  rcases gap with forward | backward
  · obtain ⟨y, hy, tie, ht⟩ := fixStrongPredictorOriented xs ys truth d0 d1 q hq forward
    exact ⟨y, hy, false, tie, ht⟩
  · have opposite : Int.ofNat ys.length * (2 * Int.ofNat xs.length) <
        q * total (cartesian xs ys)
          (fun p => acceptGap (truth p.1) (!(d0 p.1 p.2)) (!(d1 p.1 p.2))) := by
      simp only [gapComplement]
      have h := totalScale (cartesian xs ys)
        (fun p => acceptGap (truth p.1) (d0 p.1 p.2) (d1 p.1 p.2)) (-1)
      simp only [Int.neg_mul, Int.one_mul] at h
      rw [h, Int.mul_neg]
      exact backward
    obtain ⟨y, hy, tie, ht⟩ := fixStrongPredictorOriented xs ys truth
      (fun x y => !(d0 x y)) (fun x y => !(d1 x y)) q hq opposite
    exact ⟨y, hy, true, tie, ht⟩

theorem numericGapGivesStrongPredictor (mask : List Bool) (truth : List Bool → Bool)
    (d0 d1 : List Bool → Bool) (q : Int) (hq : 0 ≤ q)
    (gap : let ns := numericSeeds mask.length
           let b := 2 * Int.ofNat (2 ^ mask.length)
           let v := q * (2 * Int.ofNat (ns.countP (fun s =>
                  if truth (splitMasked mask s).1 then d1 s else d0 s)) -
                  Int.ofNat (ns.countP d0) - Int.ofNat (ns.countP d1))
           b < v ∨ b < -v) :
    ∃ fixed ∈ allSeeds (unmarked mask), ∃ flip tie : Bool,
      (q + 2) * Int.ofNat (2 ^ marked mask) <
        q * (2 * Int.ofNat ((allSeeds (marked mask)).countP (fun x =>
          let s := joinMasked mask x fixed
          predictBit tie (if flip then !(d0 s) else d0 s)
                         (if flip then !(d1 s) else d1 s) == truth x))) := by
  let xs := allSeeds (marked mask)
  let ys := allSeeds (unmarked mask)
  have lengthX : xs.length = 2 ^ marked mask := allSeedsLength _
  have lengthY : ys.length = 2 ^ unmarked mask := allSeedsLength _
  have size : xs.length * ys.length = 2 ^ mask.length := by
    rw [lengthX, lengthY, ← Nat.pow_add, markedPlusUnmarked]
  have budget : Int.ofNat ys.length * (2 * Int.ofNat xs.length) =
      2 * Int.ofNat (2 ^ mask.length) := by
    rw [← size]
    change (↑ys.length : Int) * (2 * ↑xs.length) = 2 * ↑(xs.length * ys.length)
    rw [Int.natCast_mul]
    ac_rfl
  have g := numericHybridGap mask truth d0 d1
  dsimp only at g gap
  rw [← g, ← budget] at gap
  obtain ⟨fixed, hf, flip, tie, h⟩ :=
    fixStrongPredictor xs ys truth (fun x y => d0 (joinMasked mask x y))
      (fun x y => d1 (joinMasked mask x y)) q hq gap
  rw [lengthX, totalScoreAsCount] at h
  exact ⟨fixed, hf, flip, tie, h⟩

/-- All hybrids are counted on a single common sample space of size M.
When the two endpoint counts differ by more than M/8, one step exceeds
M/q for any circuit budget q at least 8 times the number of steps. -/
theorem oneEighthForcesBudgetedHybridStep (f : Nat → Int) (n : Nat) (M q : Int)
    (hM : 0 ≤ M) (hq : 8 * Int.ofNat n ≤ q)
    (gap : M < 8 * (f n - f 0) ∨ M < 8 * (f 0 - f n)) :
    ∃ i < n, M < q * (f (i + 1) - f i) ∨ M < q * (f i - f (i + 1)) := by
  classical
  by_cases no : ∃ i < n, M < q * (f (i + 1) - f i) ∨ M < q * (f i - f (i + 1))
  · exact no
  exfalso
  have hh := hybridBound (fun i => q * f i) n M (by
    intro i hi
    have a : q * (f (i + 1) - f i) ≤ M :=
      Int.le_of_not_gt (fun gt => no ⟨i, hi, Or.inl gt⟩)
    have b : q * (f i - f (i + 1)) ≤ M :=
      Int.le_of_not_gt (fun gt => no ⟨i, hi, Or.inr gt⟩)
    rw [Int.mul_sub] at a b
    omega)
  have pos : 0 < Int.ofNat n := by
    cases n with
    | zero => simp at gap; omega
    | succ n => exact Int.ofNat_lt.mpr (Nat.succ_pos n)
  have oneSide (d : Int) (hbig : M < 8 * d)
      (hs : q * d ≤ Int.ofNat n * M) : False := by
    have hd : 0 ≤ d := by omega
    have hs' := Int.mul_lt_mul_of_pos_left hbig pos
    have hqa := Int.mul_le_mul_of_nonneg_right hq hd
    rw [Int.mul_comm 8 (Int.ofNat n), Int.mul_assoc] at hqa
    exact (Int.not_lt_of_ge hqa) (Int.lt_of_le_of_lt hs hs')
  rcases gap with h | h
  · apply oneSide (f n - f 0) h
    rw [Int.mul_sub]
    omega
  · apply oneSide (f 0 - f n) h
    rw [Int.mul_sub]
    omega

#print axioms oneEighthForcesBudgetedHybridStep
#print axioms numericGapGivesStrongPredictor
#print axioms fixHybridResponse
#print axioms fixStrongPredictor
#print axioms numericHybridGap
end Pilot
