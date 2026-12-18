import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace ThreeCubicAux

/-- Boolean transcription of the five numerical support-profile cases. -/
def allowedProfile (a b c d : Nat) : Bool :=
  decide ((a = 32 ∧ b = 32 ∧ c = 32 ∧ d = 32) ∨
    (a ≤ 4 ∧ b = 32 ∧ c = 32 ∧ d = 64) ∨
    (a ≤ 4 ∧ b = 64 ∧ c = 64 ∧ d = 64) ∨
    (a ≤ 4 ∧ b = 32 ∧ c = 64 ∧ d = 64) ∨
    (a + b < 32 ∧ c = 64 ∧ d = 64))

def profileCheck (a b c d : Nat) : Bool :=
  !decide (a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ 128 ≤ a + b + c + d ∧
    ¬ (8 ≤ a ∧ 16 ≤ b ∧ 32 ≤ c ∧ 64 ≤ d)) ||
  allowedProfile a b c d

theorem finite_size_profiles :
    (List.range 7).all (fun i =>
      (List.range 7).all (fun j =>
        (List.range 7).all (fun k =>
          (List.range 7).all (fun l =>
            profileCheck (2^i) (2^j) (2^k) (2^l))))) = true := by
  decide

/-- Coefficient bits encode the constant, three linear terms, three pairs. -/
def quadratic3 (coeff x : Nat) : Bool :=
  let p := x.testBit 0
  let q := x.testBit 1
  let r := x.testBit 2
  Bool.xor (coeff.testBit 0) (Bool.xor (coeff.testBit 1 && p)
    (Bool.xor (coeff.testBit 2 && q) (Bool.xor (coeff.testBit 3 && r)
      (Bool.xor (coeff.testBit 4 && p && q)
        (Bool.xor (coeff.testBit 5 && p && r) (coeff.testBit 6 && q && r))))))

theorem quadratic3_even_truth_weight :
    (List.range 128).all (fun c =>
      ((List.range 8).filter (quadratic3 c)).length % 2 == 0) = true := by
  decide

#print axioms finite_size_profiles
#print axioms quadratic3_even_truth_weight

end ThreeCubicAux

