import NWPrimeGrid
import NWRecoverParameter
import NWBinaryLookup

namespace Pilot

def outputSlots (a m : Nat) : Nat := (m*m)^a+a

def addressedMask (e a m p i : Nat) (seed : List Bool) : List Bool :=
  (splitMasked (parameterMask e a m p i) seed).1

def emitWord (e a m p : Nat) (table seed : List Bool) : List Bool :=
  (List.range (outputSlots a m)).map (fun i =>
    lookupByFilter false (addressedMask e a m p i seed) table)

def nwExecutable (e a : Nat) (table seed : List Bool) : List Bool :=
  match recoverParameter (seedMultiplier e a) seed.length with
  | none => []
  | some m =>
    match boundedPrime (primeBase e a m) with
    | none => []
    | some p => emitWord e a m p table seed

theorem seedMultiplierPositive (e a : Nat) : 0 < seedMultiplier e a := by
  unfold seedMultiplier
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

theorem executableOfExactLengths (e a m p : Nat) (table seed : List Bool)
    (seedExact : seed.length = seedMultiplier e a * (m*m+1))
    (primeChosen : boundedPrime (primeBase e a m) = some p) :
    nwExecutable e a table seed = emitWord e a m p table seed := by
  have lengthForm : seed.length = seedLength (seedMultiplier e a) m := by
    simpa [seedLength, Nat.pow_two, Nat.mul_add] using seedExact
  have found := recoverParameterExact (m := m) (seedMultiplierPositive e a)
  unfold nwExecutable
  rw [lengthForm, found]
  change (match boundedPrime (primeBase e a m) with
    | none => []
    | some p => emitWord e a m p table seed) = _
  rw [primeChosen]

theorem emitWordLength (e a m p : Nat) (table seed : List Bool) :
    (emitWord e a m p table seed).length = outputSlots a m := by
  simp [emitWord]

theorem emitWordCorrect (e a m p i : Nat) (table seed : List Bool)
    (hi : i < outputSlots a m) :
    (emitWord e a m p table seed).getD i false =
      table.getD (addressValue (addressedMask e a m p i seed)) false := by
  unfold emitWord
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  exact lookupByFilterCorrect false _ _

theorem boundedMalformedOutput (e a : Nat) (table seed : List Bool) :
    (nwExecutable e a table seed).length ≤ (seed.length^2)^a+a := by
  unfold nwExecutable
  cases h : recoverParameter (seedMultiplier e a) seed.length with
  | none => simp
  | some m =>
    change (match boundedPrime (primeBase e a m) with
      | none => []
      | some p => emitWord e a m p table seed).length ≤ _
    cases boundedPrime (primeBase e a m) with
    | none => simp
    | some p =>
      change (emitWord e a m p table seed).length ≤ _
      rw [emitWordLength]
      simpa only [outputSlots,Nat.pow_two] using outputBoundForAnyParsedSeed (a := a) h

theorem generatorAndMasks (e a m : Nat) (table seed : List Bool)
    (seedExact : seed.length = seedMultiplier e a * (m*m+1))
    (existsPrime : ∃ p, primeBase e a m < p ∧ p ≤ 2*primeBase e a m ∧ PrimeByDivisors p) :
    ∃ p, boundedPrime (primeBase e a m) = some p ∧
      (nwExecutable e a table seed).length = outputSlots a m ∧
      (∀ i < outputSlots a m,
        (addressedMask e a m p i seed).length = e*(m+1) ∧
        (nwExecutable e a table seed).getD i false =
          table.getD (addressValue (addressedMask e a m p i seed)) false) ∧
      (∀ i j, i < outputSlots a m → j < outputSlots a m → i ≠ j →
        marked (List.zipWith (· && ·) (parameterMask e a m p i)
                                    (parameterMask e a m p j)) ≤ 2*a) := by
  obtain ⟨p,hp,shape,overlap⟩ := finiteC3DesignGivenPrimeWindow e a m existsPrime
  rw [executableOfExactLengths e a m p table seed seedExact hp]
  refine ⟨p,hp,emitWordLength _ _ _ _ _ _,?_,overlap⟩
  intro i hi
  unfold addressedMask
  have h := (shape i).1
  have eq := seedExact.trans h.symm
  have readLen := (splitMaskedLengths (parameterMask e a m p i) seed eq).1
  exact ⟨readLen.trans (shape i).2,emitWordCorrect _ _ _ _ _ _ _ hi⟩

theorem executableEdgeControls :
    nwExecutable 0 0 [true] (List.replicate (seedMultiplier 0 0) false) = [true] ∧
    nwExecutable 1 0 [] (List.replicate (seedMultiplier 1 0) true) = [false] ∧
    nwExecutable 1 0 [true] [] = [] := by decide

#print axioms executableOfExactLengths
#print axioms emitWordCorrect
#print axioms boundedMalformedOutput
#print axioms generatorAndMasks
#print axioms executableEdgeControls
end Pilot
