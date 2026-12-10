import NWGateBridge

namespace Pilot

def uniformDenom (a b m : Nat) : Nat :=
  witnessCircuitCap a (outputSlots a m) (m^b+b)

theorem powerPlusBound (m b r : Nat) (hb : b ≤ r) :
    m^b+b ≤ (b+1)*(m+1)^r := by
  have hp : m^b ≤ (m+1)^r :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : m ≤ m+1) b)
      (Nat.pow_le_pow_right (by omega : 0 < m+1) hb)
  have hlo : 1 ≤ (m+1)^r := Nat.pow_pos (by omega)
  have hb' : b ≤ b*(m+1)^r := by
    simpa using Nat.mul_le_mul_left b hlo
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem denomPolynomial (a b m : Nat) :
    uniformDenom a b m ≤
      (2*(b+1) + (8 + 5*2^(2*a))*(a+1) + 4)*(m+1)^(max (2*a) b) := by
  let r := max (2*a) b
  let W := (m+1)^r
  let K := 8+5*2^(2*a)
  have ha : outputSlots a m ≤ (a+1)*W := by
    unfold outputSlots
    rw [← Nat.pow_two, ← Nat.pow_mul]
    have hp : m^(2*a) ≤ W :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega : m ≤ m+1) _)
        (Nat.pow_le_pow_right (by omega : 0 < m+1) (Nat.le_max_left _ _))
    have hlo : 1 ≤ W := Nat.pow_pos (by omega)
    have hmul : a ≤ a*W := by simpa using Nat.mul_le_mul_left a hlo
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hb : m^b+b ≤ (b+1)*W := powerPlusBound m b r (Nat.le_max_right _ _)
  have h4 : 4 ≤ 4*W := by
    have hlo : 1 ≤ W := Nat.pow_pos (by omega)
    simpa using Nat.mul_le_mul_left 4 hlo
  change 2*(m^b+b) + K*outputSlots a m + 4 ≤ (2*(b+1)+K*(a+1)+4)*W
  rw [Nat.add_mul (2*(b+1)+K*(a+1)) 4 W, Nat.add_mul (2*(b+1)) (K*(a+1)) W, Nat.mul_assoc 2, Nat.mul_assoc K]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hb) (Nat.mul_le_mul_left K ha)) h4

theorem hardTableUniform (B : TaggedBasis Op) (a b : Nat)
    (primeWindow : ∀ e m, ∃ p, primeBase e a m < p ∧ p ≤ 2*primeBase e a m ∧ PrimeByDivisors p) :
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
          8 * (Δ.natAbs : Int) ≤ (2:Int)^d * (2:Int)^n := by
  refine ⟨uniformDenom a b, ?_, denomPolynomial a b, ?_⟩
  · intro m
    unfold uniformDenom witnessCircuitCap
    omega
  · intro e
    refine ⟨nwExecutable e a, ?_⟩
    intro m table test out ht hb hh
    have hq : 8 * Int.ofNat (outputSlots a m) ≤ Int.ofNat (uniformDenom a b m) := by
      have h := capDominatesHybridError a (outputSlots a m) (m^b+b)
      change 8 * outputSlots a m ≤ uniformDenom a b m at h
      change 8 * (↑(outputSlots a m) : Int) ≤ ↑(uniformDenom a b m)
      omega
    apply taggedNumericFooling B e a m table test out (Int.ofNat (uniformDenom a b m))
      hq hb (primeWindow e m)
    dsimp only
    intro c hs hb'
    have hsmall : c.length ≤ uniformDenom a b m := by
      unfold uniformDenom witnessCircuitCap
      have hf := Nat.mul_le_mul_left 2 ht
      rw [Nat.add_mul, Nat.mul_comm (5*2^(2*a)) (outputSlots a m)]
      omega
    exact hh c hsmall hb'

#print axioms denomPolynomial
#print axioms hardTableUniform
end Pilot
