import Mathlib.NumberTheory.Bertrand
import NWQuantifierOrder
import NWStackPrime

namespace Pilot

theorem divisorPrimeOfMathlibPrime {p : Nat} (h : Nat.Prime p) : PrimeByDivisors p :=
  ⟨h.one_lt, h.eq_one_or_self_of_dvd⟩

theorem primeWindowBertrand (e a m : Nat) :
    ∃ p, primeBase e a m < p ∧ p ≤ 2*primeBase e a m ∧ PrimeByDivisors p := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (primeBase e a m)
    (Nat.ne_of_gt (primeBasePositive e a m))
  exact ⟨p,lo,hi,divisorPrimeOfMathlibPrime hp⟩

theorem stackPrimeAlwaysFound (e a m : Nat) :
    ∃ p, stackBoundedPrime (primeBase e a m) = some p := by
  rw [stackBoundedPrime_eq]
  exact boundedPrimeComplete _ (primeWindowBertrand e a m)

theorem bertrandExecutableLength (e a m : Nat) (table seed : List Bool)
    (hs : seed.length = seedMultiplier e a * (m*m+1)) :
    (nwStackPrime e a table seed).length = outputSlots a m := by
  rw [nwStackPrime_eq]
  obtain ⟨_,_,len,_⟩ := generatorAndMasks e a m table seed hs (primeWindowBertrand e a m)
  exact len

/-- All the same order and counting constraints as the native theorem, with
    no remaining hypothesis on the existence of the auxiliary primes. -/
theorem hardTableUniformBertrand (B : TaggedBasis Op) (a b : Nat) :
    ∃ q : Nat → Nat,
      (∀ m, 0 < q m) ∧
      (∀ m, q m ≤ (2*(b+1)+(8+5*2^(2*a))*(a+1)+4)*(m+1)^(max (2*a) b)) ∧
      ∀ e, ∃ G : List Bool → List Bool → List Bool,
        ∀ m table (test : List (Op × List Nat)) (out : Nat),
          test.length ≤ m^b+b →
          (∀ g ∈ test, AllowedOp B g.1 ∧ g.2.length ≤ 2) →
          (∀ c : List (Op × List Nat),
            c.length ≤ q m →
            (∀ g ∈ c, AllowedOp B g.1 ∧ g.2.length ≤ 2) →
            let ell := e*(m+1)
            (q m : Int) * (2 * Int.ofNat (indexedAccept ell (fun x =>
              wire (c.foldl (runTagged B) x) (ell+c.length-1) == table.getD (addressValue x) false))) ≤
              ((q m : Int)+2) * Int.ofNat (2^ell)) →
          let n := outputSlots a m
          let d := seedMultiplier e a * (m*m+1)
          let Δ := scaledEndpointDifference n d (G table) (fun r => wire (test.foldl (runTagged B) r) out)
          8 * (Δ.natAbs : Int) ≤ (2:Int)^d * (2:Int)^n :=
  hardTableUniform B a b (fun e m => primeWindowBertrand e a m)

#print axioms primeWindowBertrand
#print axioms stackPrimeAlwaysFound
#print axioms bertrandExecutableLength
#print axioms hardTableUniformBertrand
end Pilot
