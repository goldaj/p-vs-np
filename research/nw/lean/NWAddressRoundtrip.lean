import NWSeedSplit
import NWBinaryLookup
import NWExecutable
import NWHybridWords

namespace Pilot

private theorem seedCons (n i : Nat) :
    seedFromIndex (n+1) i = Nat.testBit i 0 :: seedFromIndex n (i/2) := by
  simp [seedFromIndex, List.range_succ_eq_map, Nat.testBit_succ]

theorem addressOfNumericSeed (n i : Nat) (hi : i < 2 ^ n) :
    addressValue (seedFromIndex n i) = i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    simp [this, seedFromIndex, addressValue]
  | succ n ih =>
    have h : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    rw [seedCons, addressValue, ih _ h]
    simp [bitOffset, Nat.testBit_zero]
    split <;> omega

theorem addressBound (w : List Bool) : addressValue w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w h =>
    simp only [addressValue, List.length_cons, Nat.pow_succ]
    cases b <;> simp [bitOffset] <;> omega

theorem numericSeedOfAddress (w : List Bool) :
    seedFromIndex w.length (addressValue w) = w := by
  have hw : w ∈ numericSeeds w.length := (numericSeedsPerm _).mem_iff.mpr ((memAllSeeds _ _).mpr rfl)
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hw
  rw [← he, indexSeedLength, addressOfNumericSeed _ _ (List.mem_range.mp hi)]

theorem countByNumericAddress (n : Nat) (f : List Bool → Bool) :
    (List.range (2 ^ n)).countP (fun i => f (seedFromIndex n i)) =
      (allSeeds n).countP f := by
  change (List.range (2 ^ n)).countP (f ∘ seedFromIndex n) = _
  rw [← List.countP_map]
  exact (numericSeedsPerm n).countP_eq _

#print axioms addressOfNumericSeed
#print axioms addressBound
#print axioms numericSeedOfAddress
#print axioms countByNumericAddress


/- Connect the executable's exact indexing semantics to the finite hybrid.
   The conclusion predicts an entry of the supplied table, not a circuit bound. -/
theorem executableHybridPredictor (e a m : Nat) (table : List Bool)
    (test : List Bool → Bool) (q : Int)
    (hq : 8 * Int.ofNat (outputSlots a m) ≤ q)
    (existsPrime : ∃ p, primeBase e a m < p ∧ p ≤ 2*primeBase e a m ∧ PrimeByDivisors p)
    (gap :
      let d := seedMultiplier e a * (m*m+1)
      let n := outputSlots a m
      let f := fun j => hybridCount n j (allSeeds d) (nwExecutable e a table) test
      let M := (2:Int)^d * (2:Int)^n
      M < 8 * (f n - f 0) ∨ M < 8 * (f 0 - f n)) :
    let d := seedMultiplier e a * (m*m+1)
    let ell := e*(m+1)
    ∃ p, boundedPrime (primeBase e a m) = some p ∧
    ∃ i k, i+1+k = outputSlots a m ∧
      let mask := parameterMask e a m p i ++ List.replicate k false
      ∃ fixed ∈ allSeeds (unmarked mask), ∃ flip tie : Bool,
        (q+2) * Int.ofNat (2^ell) <
          q * (2 * Int.ofNat ((allSeeds ell).countP (fun x =>
            let u := joinMasked mask x fixed
            let v0 := test (pivotWord i (nwExecutable e a table (u.take d)) false (u.drop d))
            let v1 := test (pivotWord i (nwExecutable e a table (u.take d)) true (u.drop d))
            predictBit tie (if flip then !v0 else v0)
                           (if flip then !v1 else v1) == table.getD (addressValue x) false))) := by
  obtain ⟨p,hp,shape,_⟩ := finiteC3DesignGivenPrimeWindow e a m existsPrime
  refine ⟨p,hp,?_⟩
  apply concreteHybridFindsFixedWord (outputSlots a m) (parameterMask e a m p)
    (seedMultiplier e a * (m*m+1)) (e*(m+1))
    (fun x => table.getD (addressValue x) false) (nwExecutable e a table) test q hq
  · intro i _
    exact shape i
  · intro s hs
    rw [executableOfExactLengths e a m p table s ((memAllSeeds _ _).mp hs) hp]
    exact emitWordLength _ _ _ _ _ _
  · intro s hs i hi
    rw [executableOfExactLengths e a m p table s ((memAllSeeds _ _).mp hs) hp]
    exact emitWordCorrect _ _ _ _ _ _ _ hi
  · exact gap

#print axioms executableHybridPredictor
end Pilot
