import NWConditioning

namespace Pilot

def hybridWord (i : Nat) (real random : List Bool) : List Bool :=
  real.take i ++ random.drop i

theorem hybridWordZero (real random : List Bool) : hybridWord 0 real random = random := by
  simp [hybridWord]

theorem hybridWordLast (n : Nat) (real random : List Bool)
    (a : real.length = n) (b : random.length = n) : hybridWord n real random = real := by
  have ta : real.length ≤ n := by omega
  have db : random.length ≤ n := by omega
  rw [hybridWord, List.take_of_length_le ta, List.drop_of_length_le db, List.append_nil]

theorem totalDropNoise (i k : Nat) (f : List Bool → Int) :
    total (allSeeds (i+k)) (fun w => f (w.drop i)) =
      Int.ofNat (2^i) * total (allSeeds k) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+k = (i+k)+1 by omega, allSeeds, totalAppend, totalMap, totalMap]
    change total (allSeeds (i+k)) (fun w => f (w.drop i)) +
      total (allSeeds (i+k)) (fun w => f (w.drop i)) = _
    rw [ih, Nat.pow_succ]
    have cast (i : Nat) : Int.ofNat (2^i) = (2:Int)^i := by
      change (↑(2^i) : Int) = _
      simp
    have times : Int.ofNat (2^i * 2) = (2:Int)^i * 2 := by
      change (↑(2^i * 2) : Int) = _
      simp
    rw [cast, times, show (2:Int) = 1+1 by decide, Int.mul_add, Int.mul_one, Int.add_mul]

theorem dropAfterPivot (i : Nat) (r : List Bool) :
    r.drop i = (r[i]?.toList) ++ r.drop (i+1) := by
  induction i generalizing r with
  | zero => cases r <;> rfl
  | succ i ih => cases r with
    | nil => rfl
    | cons h t => exact ih t

def pivotWord (i : Nat) (real : List Bool) (coin : Bool) (tail : List Bool) : List Bool :=
  real.take i ++ coin :: tail

theorem hybridPivotBefore (i : Nat) (real random : List Bool) (hi : i < random.length) :
    hybridWord i real random = pivotWord i real random[i] (random.drop (i+1)) := by
  unfold hybridWord pivotWord
  rw [dropAfterPivot i random, List.getElem?_eq_getElem hi]
  rfl

theorem hybridPivotAfter (i : Nat) (real random : List Bool) (hi : i < real.length) :
    hybridWord (i+1) real random = pivotWord i real real[i] (random.drop (i+1)) := by
  unfold hybridWord pivotWord
  rw [List.take_succ_eq_append_getElem hi, List.append_assoc]
  rfl

def hybridCount (n i : Nat) (ss : List α) (word : α → List Bool)
    (test : List Bool → Bool) : Int :=
  total ss (fun s => total (allSeeds n) (fun r => scoreBit (test (hybridWord i (word s) r))))

theorem totalCongrOn {α : Type} (ls : List α) (f g : α → Int)
    (h : ∀ a ∈ ls, f a = g a) : total ls f = total ls g := by
  induction ls with
  | nil => rfl
  | cons a t ih => rw [total, total, h a (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem totalSub {α : Type} (ls : List α) (f g : α → Int) :
    total ls f - total ls g = total ls (fun x => f x - g x) := by
  induction ls with
  | nil => rfl
  | cons a t ih => simp only [total]; omega

theorem hybridOneSeedGap (i k : Nat) (real : List Bool) (hi : i < real.length)
    (test : List Bool → Bool) :
    total (allSeeds (i+1+k)) (fun r => scoreBit (test (hybridWord (i+1) real r))) -
    total (allSeeds (i+1+k)) (fun r => scoreBit (test (hybridWord i real r))) =
      Int.ofNat (2^i) * total (allSeeds k) (fun t =>
        acceptGap real[i] (test (pivotWord i real false t)) (test (pivotWord i real true t))) := by
  let response := fun b t => test (pivotWord i real b t)
  let tBefore := fun z : List Bool => scoreBit (response (z.headD false) z.tail)
  let tAfter := fun z : List Bool => scoreBit (response real[i] z.tail)
  have before :
      total (allSeeds (i+1+k)) (fun r => scoreBit (test (hybridWord i real r))) =
      total (allSeeds (i+1+k)) (fun r => tBefore (r.drop i)) := by
    apply totalCongrOn
    intro w hw
    have size := (memAllSeeds w (i+1+k)).1 hw
    have wi : i < w.length := by omega
    rw [hybridPivotBefore _ _ _ wi]
    unfold tBefore response
    rw [dropAfterPivot i w, List.getElem?_eq_getElem wi]
    rfl
  have after :
      total (allSeeds (i+1+k)) (fun r => scoreBit (test (hybridWord (i+1) real r))) =
      total (allSeeds (i+1+k)) (fun r => tAfter (r.drop i)) := by
    apply totalCongrOn
    intro w hw
    have size := (memAllSeeds w (i+1+k)).1 hw
    have wi : i < w.length := by omega
    rw [hybridPivotAfter _ _ _ hi]
    unfold tAfter response
    rw [dropAfterPivot i w, List.getElem?_eq_getElem wi]
    rfl
  rw [before, after, show i+1+k=i+(k+1) by omega, totalDropNoise, totalDropNoise, ← Int.mul_sub]
  rw [allSeeds, totalAppend, totalMap, totalMap, totalAppend, totalMap, totalMap]
  rw [← totalAdd, ← totalAdd, totalSub]
  apply congrArg (Int.ofNat (2^i) * ·)
  apply totalCongrOn
  intro t _
  change scoreBit (response real[i] t) + scoreBit (response real[i] t) -
    (scoreBit (response false t) + scoreBit (response true t)) =
      acceptGap real[i] (response false t) (response true t)
  cases real[i] <;> simp only [acceptGap, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem hybridConcreteStep (i k : Nat) (ss : List α) (word : α → List Bool)
    (test : List Bool → Bool) (h : ∀ x ∈ ss, i < (word x).length) :
    hybridCount (i+1+k) (i+1) ss word test - hybridCount (i+1+k) i ss word test =
      Int.ofNat (2^i) * total ss (fun s => total (allSeeds k) (fun t =>
        acceptGap ((word s).getD i false)
          (test (pivotWord i (word s) false t)) (test (pivotWord i (word s) true t)))) := by
  unfold hybridCount
  rw [totalSub, ← totalScale]
  apply totalCongrOn
  intro s hs
  have valid := h s hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem valid]
  exact hybridOneSeedGap i k (word s) valid test

#print axioms hybridConcreteStep


theorem hybridEndpointGapGivesPivot (n : Nat) (ss : List α) (word : α → List Bool)
    (test : List Bool → Bool) (q : Int) (hq : 8 * Int.ofNat n ≤ q)
    (lengths : ∀ s ∈ ss, (word s).length = n)
    (gap : let f := fun j => hybridCount n j ss word test
           let M := Int.ofNat ss.length * (2:Int)^n
           M < 8 * (f n - f 0) ∨ M < 8 * (f 0 - f n)) :
    ∃ i k, i+1+k = n ∧
      let S := total ss (fun s => total (allSeeds k) (fun t =>
        acceptGap ((word s).getD i false)
          (test (pivotWord i (word s) false t)) (test (pivotWord i (word s) true t))))
      let T := 2 * Int.ofNat ss.length * (2:Int)^k
      T < q * S ∨ T < -(q * S) := by
  let f := fun j => hybridCount n j ss word test
  let M := Int.ofNat ss.length * (2:Int)^n
  have hM : 0 ≤ M :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (Int.pow_pos (by decide)))
  obtain ⟨i, hi, step⟩ := oneEighthForcesBudgetedHybridStep f n M q hM hq gap
  let k := n - (i+1)
  have decomposition : i+1+k = n := by omega
  have lengths' (s : α) (hs : s ∈ ss) : i < (word s).length := by rw [lengths s hs]; exact hi
  refine ⟨i,k,decomposition,?_⟩
  let S := total ss (fun s => total (allSeeds k) (fun t =>
    acceptGap ((word s).getD i false)
      (test (pivotWord i (word s) false t)) (test (pivotWord i (word s) true t))))
  let T := 2 * Int.ofNat ss.length * (2:Int)^k
  have exactStep : f (i+1) - f i = (2:Int)^i * S := by
    have hh := hybridConcreteStep i k ss word test lengths'
    rw [decomposition] at hh
    change f (i+1) - f i = _
    have cast (i : Nat) : Int.ofNat (2^i) = (2:Int)^i := by
      change (↑(2^i) : Int) = _
      exact Int.natCast_pow 2 i
    rw [cast] at hh
    exact hh
  have capacity : M = (2:Int)^i * T := by
    unfold M T
    rw [← decomposition, Int.pow_add, Int.pow_succ]
    ac_rfl
  change T < q*S ∨ T < -(q*S)
  have positive : 0 < (2:Int)^i := Int.pow_pos (by decide)
  have algebra : q * ((2:Int)^i * S) = (2:Int)^i * (q * S) := by ac_rfl
  rcases step with a | b
  · rw [capacity, exactStep, algebra] at a
    exact Or.inl ((Int.mul_lt_mul_left positive).1 a)
  · have opposite : f i - f (i+1) = -(f (i+1) - f i) := by omega
    rw [capacity, opposite, exactStep, Int.mul_neg, algebra, ← Int.mul_neg] at b
    exact Or.inr ((Int.mul_lt_mul_left positive).1 b)

#print axioms hybridEndpointGapGivesPivot


theorem uniformAppendSums (d k : Nat) (f : List Bool → Int) :
    total (allSeeds (d+k)) f =
      total (allSeeds d) (fun s => total (allSeeds k) (fun t => f (s ++ t))) := by
  induction d generalizing f with
  | zero => simp [allSeeds, total]
  | succ d ih =>
    rw [show d+1+k=(d+k)+1 by omega, allSeeds, totalAppend, totalMap, totalMap]
    rw [ih, ih]
    symm
    rw [allSeeds, totalAppend, totalMap, totalMap]
    rfl

theorem splitMaskAppendLow (m1 m2 s1 s2 : List Bool) (h : s1.length = m1.length) :
    splitMasked (m1 ++ m2) (s1 ++ s2) =
      let p := splitMasked m1 s1
      let q := splitMasked m2 s2
      (p.1 ++ q.1, p.2 ++ q.2) := by
  induction m1 generalizing s1 with
  | nil =>
    cases s1 with
    | nil => rfl
    | cons hd tl => simp at h
  | cons hd tl ih =>
    cases s1 with
    | nil => simp at h
    | cons b bs =>
      have hb : bs.length = tl.length := by simpa using h
      cases hd <;> simp [splitMasked, ih bs hb]

theorem splitAllFalse (n : Nat) (s : List Bool) (h : s.length = n) :
    splitMasked (List.replicate n false) s = ([], s) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => rfl
    | cons b bs => simp at h
  | succ n ih =>
    cases s with
    | nil => simp at h
    | cons b bs =>
      have hh : bs.length = n := by simpa using h
      simp [List.replicate_succ, splitMasked, ih _ hh]

theorem appendNoiseMask (m s t : List Bool) (k : Nat)
    (hs : s.length = m.length) (ht : t.length = k) :
    (splitMasked (m ++ List.replicate k false) (s ++ t)).1 = (splitMasked m s).1 := by
  rw [splitMaskAppendLow m _ s t hs, splitAllFalse k t ht]
  simp

/-- Count a pivot using exactly the numerical seeds of the hub and an independent
suffix, with each seed extended by the suffix on the complement of the mask. -/
theorem appendNoiseResponseGap (m : List Bool) (k : Nat) (truth : List Bool → Bool)
    (d0 d1 : List Bool → Bool) :
    let fullMask := m ++ List.replicate k false
    total (allSeeds m.length) (fun s => total (allSeeds k) (fun t =>
      acceptGap (truth (splitMasked m s).1) (d0 (s ++ t)) (d1 (s ++ t)))) =
      let ns := numericSeeds fullMask.length
      2 * Int.ofNat (ns.countP (fun s => if truth (splitMasked fullMask s).1 then d1 s else d0 s)) -
        Int.ofNat (ns.countP d0) - Int.ofNat (ns.countP d1) := by
  let fullMask := m ++ List.replicate k false
  let f := fun s => acceptGap (truth (splitMasked fullMask s).1) (d0 s) (d1 s)
  have link : total (allSeeds m.length) (fun s => total (allSeeds k) (fun t =>
     acceptGap (truth (splitMasked m s).1) (d0 (s ++ t)) (d1 (s ++ t)))) =
       total (allSeeds fullMask.length) f := by
    have hl : fullMask.length = m.length + k := by simp [fullMask]
    rw [hl, uniformAppendSums]
    apply totalCongrOn
    intro s hs
    apply totalCongrOn
    intro t ht
    dsimp [f]
    rw [appendNoiseMask m s t k ((memAllSeeds _ _).1 hs) ((memAllSeeds _ _).1 ht)]
  change _ = _
  rw [link]
  dsimp only [f]
  rw [totalGapAsCounts]
  rw [← (numericSeedsPerm fullMask.length).countP_eq,
      ← (numericSeedsPerm fullMask.length).countP_eq,
      ← (numericSeedsPerm fullMask.length).countP_eq]

#print axioms appendNoiseResponseGap


theorem concreteHybridFindsFixedWord (n : Nat) (masks : Nat → List Bool) (d ell : Nat)
    (truth : List Bool → Bool) (word : List Bool → List Bool)
    (test : List Bool → Bool) (q : Int) (hq : 8 * Int.ofNat n ≤ q)
    (hMasks : ∀ i < n, (masks i).length = d ∧ marked (masks i) = ell)
    (hWords : ∀ s ∈ allSeeds d, (word s).length = n)
    (hbit : ∀ s ∈ allSeeds d, ∀ i < n,
      (word s).getD i false = truth (splitMasked (masks i) s).1)
    (gap : let f := fun j => hybridCount n j (allSeeds d) word test
           let M := (2:Int)^d * (2:Int)^n
           M < 8 * (f n - f 0) ∨ M < 8 * (f 0 - f n)) :
    ∃ i k, i+1+k = n ∧
      let m := masks i ++ List.replicate k false
      ∃ fixed ∈ allSeeds (unmarked m), ∃ flip tie : Bool,
        (q+2) * Int.ofNat (2^ell) <
          q * (2 * Int.ofNat ((allSeeds ell).countP (fun x =>
            let u := joinMasked m x fixed
            let v0 := test (pivotWord i (word (u.take d)) false (u.drop d))
            let v1 := test (pivotWord i (word (u.take d)) true (u.drop d))
            predictBit tie (if flip then !v0 else v0)
                           (if flip then !v1 else v1) == truth x))) := by
  have cast (i : Nat) : Int.ofNat (2^i) = (2:Int)^i := by
    change (↑(2^i) : Int) = _
    exact Int.natCast_pow 2 i
  have sample : Int.ofNat (allSeeds d).length = (2:Int)^d := by rw [allSeedsLength, cast]
  have gg := hybridEndpointGapGivesPivot n (allSeeds d) word test q hq hWords (by simpa only [sample] using gap)
  obtain ⟨i,k,decomp,h⟩ := gg
  have hi : i < n := by omega
  obtain ⟨len,selected⟩ := hMasks i hi
  let m := masks i ++ List.replicate k false
  let resp := fun b (u : List Bool) => test (pivotWord i (word (u.take d)) b (u.drop d))
  let S := total (allSeeds d) (fun s => total (allSeeds k) (fun t =>
    acceptGap ((word s).getD i false)
      (test (pivotWord i (word s) false t)) (test (pivotWord i (word s) true t))))
  let T := 2 * Int.ofNat (allSeeds d).length * (2:Int)^k
  change T < q * S ∨ T < -(q * S) at h
  have exactS := appendNoiseResponseGap (masks i) k truth (resp false) (resp true)
  have transport :
      S = total (allSeeds (masks i).length) (fun s => total (allSeeds k) (fun t =>
        acceptGap (truth (splitMasked (masks i) s).1) (resp false (s++t)) (resp true (s++t)))) := by
    rw [len]
    apply totalCongrOn
    intro s hs
    have dLen := (memAllSeeds s d).1 hs
    apply totalCongrOn
    intro t _
    unfold resp
    rw [← dLen, List.take_left, List.drop_left, hbit s hs i hi]
  have sizeEq : T = 2 * Int.ofNat (2^m.length) := by
    have ml : m.length = d+k := by simp [m,len]
    unfold T
    rw [ml, sample, cast, Int.pow_add, Int.mul_assoc]
  rw [transport, exactS, sizeEq] at h
  have qnonneg : 0 ≤ q := Int.le_trans (Int.mul_nonneg (by decide) (Int.natCast_nonneg n)) hq
  obtain ⟨fixed,hf,flip,tie,hh⟩ := numericGapGivesStrongPredictor m truth
    (resp false) (resp true) q qnonneg h
  have msize : marked m = ell := by
    simp [m, marked, List.countP_append, ← selected]
  rw [msize] at hh
  exact ⟨i,k,decomp,fixed,hf,flip,tie,hh⟩

#print axioms concreteHybridFindsFixedWord
end Pilot
