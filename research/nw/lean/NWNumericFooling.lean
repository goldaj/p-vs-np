import NWConcretePivot
namespace Pilot

def indexedAccept (bits : Nat) (test : List Bool → Bool) : Nat :=
  (List.range (2^bits)).countP (fun n => test (seedFromIndex bits n))

theorem totalScoreCount {α : Type} (ls : List α) (test : α → Bool) :
    total ls (fun x => scoreBit (test x)) = Int.ofNat (ls.countP test) := by
  induction ls with
  | nil => rfl
  | cons a t ih =>
    rw [total, ih]
    cases h : test a <;> simp [h, scoreBit, Int.add_comm]

theorem totalScoreIndexed (n : Nat) (test : List Bool → Bool) :
    total (allSeeds n) (fun x => scoreBit (test x)) = Int.ofNat (indexedAccept n test) := by
  rw [totalScoreCount, indexedAccept, countByNumericAddress]

theorem totalConstantScore {α : Type} (xs : List α) (z : Int) :
    total xs (fun _ => z) = Int.ofNat xs.length*z := by
  induction xs with
  | nil => simp [total]
  | cons a t ih =>
    rw [total, ih, List.length_cons]
    change z + (↑t.length : Int)*z = (↑(t.length+1) : Int)*z
    rw [Int.natCast_add, Int.add_mul]
    simp [Int.add_comm]

theorem hybridEndpointsIndexed (n d : Nat) (word : List Bool → List Bool)
    (test : List Bool → Bool) (hw : ∀ s ∈ allSeeds d, (word s).length = n) :
    hybridCount n n (allSeeds d) word test =
      (2:Int)^n * Int.ofNat (indexedAccept d (test ∘ word)) ∧
    hybridCount n 0 (allSeeds d) word test =
      (2:Int)^d * Int.ofNat (indexedAccept n test) := by
  have powcast (k : Nat) : Int.ofNat (2^k) = (2:Int)^k := Int.natCast_pow 2 k
  constructor
  · unfold hybridCount
    calc
      _ = total (allSeeds d) (fun s => (2:Int)^n * scoreBit (test (word s))) := by
        apply totalCongrOn
        intro s hs
        calc
          _ = total (allSeeds n) (fun _ => scoreBit (test (word s))) := by
            apply totalCongrOn
            intro r hr
            rw [hybridWordLast n _ _ (hw s hs) ((memAllSeeds _ _).mp hr)]
          _ = _ := by rw [totalConstantScore, allSeedsLength, powcast]
      _ = _ := by
        rw [← totalScoreIndexed]
        induction (allSeeds d) with
        | nil => simp [total]
        | cons a t ih => rw [total, total, ih, Int.mul_add]; rfl
  · unfold hybridCount
    simp only [hybridWordZero]
    rw [totalConstantScore, allSeedsLength, powcast, totalScoreIndexed]

def scaledEndpointDifference (n d : Nat) (word : List Bool → List Bool)
    (test : List Bool → Bool) : Int :=
  (2:Int)^n * Int.ofNat (indexedAccept d (test ∘ word)) -
    (2:Int)^d * Int.ofNat (indexedAccept n test)

theorem noSmallAgreementImpliesNumericFooling (e a m : Nat) (table : List Bool)
    (test : List SemGate) (out : Nat) (q : Int)
    (hq : 8 * Int.ofNat (outputSlots a m) ≤ q)
    (hd : ∀ g ∈ test, InBinaryBasis g ∧ g.2.length ≤ 2)
    (prime : ∃ P, primeBase e a m < P ∧ P ≤ 2*primeBase e a m ∧ PrimeByDivisors P)
    (hard :
      let ell := e*(m+1)
      ∀ c : List SemGate,
        c.length ≤ (outputSlots a m)*(5*2^(2*a))+2*test.length+4 →
        (∀ g ∈ c, InBinaryBasis g ∧ g.2.length ≤ 2) →
        q * (2 * Int.ofNat (indexedAccept ell (fun x =>
          wire (c.foldl runGate x) (ell+c.length-1) == table.getD (addressValue x) false))) ≤
          (q+2) * Int.ofNat (2^ell)) :
    let d := seedMultiplier e a * (m*m+1)
    let n := outputSlots a m
    let Δ := scaledEndpointDifference n d (nwExecutable e a table) (fun r => wire (test.foldl runGate r) out)
    8 * (Δ.natAbs : Int) ≤ (2:Int)^d * (2:Int)^n := by
  let d := seedMultiplier e a * (m*m+1)
  let n := outputSlots a m
  let word := nwExecutable e a table
  let t := fun r => wire (test.foldl runGate r) out
  have lens : ∀ s ∈ allSeeds d, (word s).length = n := by
    intro s hs
    obtain ⟨_,_,len,_⟩ := generatorAndMasks e a m table s ((memAllSeeds _ _).mp hs) prime
    exact len
  have hs := hybridEndpointsIndexed n d word t lens
  have signed :
      scaledEndpointDifference n d word t =
        hybridCount n n (allSeeds d) word t - hybridCount n 0 (allSeeds d) word t := by
    rw [hs.1, hs.2]; rfl
  apply Classical.byContradiction
  intro h
  have split :
      (2:Int)^d * (2:Int)^n < 8 * (hybridCount n n (allSeeds d) word t - hybridCount n 0 (allSeeds d) word t) ∨
      (2:Int)^d * (2:Int)^n < 8 * (hybridCount n 0 (allSeeds d) word t - hybridCount n n (allSeeds d) word t) := by
    change ¬ (8 * ((scaledEndpointDifference n d word t).natAbs : Int) ≤ (2:Int)^d * (2:Int)^n) at h
    rw [signed] at h
    omega
  obtain ⟨c,hc,hbasis,good⟩ := executableGapGivesSmallCircuit e a m table test out q hq hd prime split
  have bad := hard c hc hbasis
  unfold indexedAccept at bad
  rw [countByNumericAddress (e*(m+1)) (fun x => wire (c.foldl runGate x) (e*(m+1)+c.length-1) == table.getD (addressValue x) false)] at bad
  exact (Int.not_lt_of_ge bad) good

#print axioms hybridEndpointsIndexed
#print axioms noSmallAgreementImpliesNumericFooling
end Pilot
