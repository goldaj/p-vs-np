import NWUnaryStacks

namespace Pilot

def stackDivides (p d : Nat) : Bool :=
  if d = 0 then p == 0 else
    (stackRun p ([], List.replicate d ())).1.1.isEmpty

theorem stackDividesCorrect (p d : Nat) : stackDivides p d = (p%d == 0) := by
  by_cases z : d = 0
  · subst d; simp [stackDivides]
  · have h := (stackRemainderExact d p (by omega)).1
    unfold stackDivides
    rw [ite_eq_right z, ← h]
    cases (stackRun p ([],List.replicate d ())).1.1 <;> rfl

def stackPrime (p : Nat) : Bool :=
  1 < p && (List.range (p+1)).all (fun d => !stackDivides p d || d == 1 || d == p)

theorem stackPrime_eq (p : Nat) : stackPrime p = primeTrial p := by
  simp [stackPrime,primeTrial,stackDividesCorrect]

def stackBoundedPrime (m : Nat) : Option Nat :=
  (List.range (2*m+1)).find? (fun p => m < p && stackPrime p)

theorem stackBoundedPrime_eq (m : Nat) : stackBoundedPrime m = boundedPrime m := by
  simp [stackBoundedPrime,boundedPrime,stackPrime_eq]

def nwStackPrime (e a : Nat) (table seed : List Bool) : List Bool :=
  (recoverParameter (seedMultiplier e a) seed.length).toList.flatMap (fun m =>
    (stackBoundedPrime (primeBase e a m)).toList.flatMap (fun p =>
      emitWord e a m p table seed))

theorem nwStackPrime_eq (e a : Nat) (table seed : List Bool) :
    nwStackPrime e a table seed = nwExecutable e a table seed := by
  unfold nwStackPrime nwExecutable
  cases h : recoverParameter (seedMultiplier e a) seed.length with
  | none => rfl
  | some m =>
    have he := stackBoundedPrime_eq (primeBase e a m)
    cases h' : boundedPrime (primeBase e a m) <;> rw [h'] at he <;> simp [h',he]

def actualStackSearchBudget (e a : Nat) (seed : List Bool) : Nat :=
  match recoverParameter (seedMultiplier e a) seed.length with
  | none => 0
  | some m => trialStackBudget (primeBase e a m)

theorem allSeedStackSearchBudget (e a : Nat) (seed : List Bool) :
    actualStackSearchBudget e a seed ≤ 3*(2*(e+a+2)*(seed.length+1)+1)^3 := by
  unfold actualStackSearchBudget
  cases found : recoverParameter (seedMultiplier e a) seed.length with
  | none => exact Nat.zero_le _
  | some m =>
    have hm := (recoverParameterSound found).2
    have primary := stackBudgetAllCandidates (primeBase e a m)
    have h := Nat.le_trans (primeBaseLinear e a m) (Nat.mul_le_mul_left (e+a+2) (by omega : m+1 ≤ seed.length+1))
    have cap : 2*primeBase e a m+1 ≤ 2*(e+a+2)*(seed.length+1)+1 := by
      rw [Nat.mul_assoc 2]
      omega
    exact Nat.le_trans primary (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left cap 3))

theorem stackPrimeControls :
    stackBoundedPrime 0 = none ∧ stackBoundedPrime 1 = some 2 ∧
    stackBoundedPrime 12 = some 13 ∧ stackBoundedPrime 24 = some 29 := by decide

#print axioms stackDividesCorrect
#print axioms nwStackPrime_eq
#print axioms allSeedStackSearchBudget
#print axioms stackPrimeControls
end Pilot
