import NWExecutable
namespace Pilot

def remainderTick (d r : Nat) : Nat := if r+1 = d then 0 else r+1

def boundedRemainder (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => remainderTick d (boundedRemainder d n)

theorem boundedRemainderCorrect (d n : Nat) (hd : 0 < d) :
    boundedRemainder d n = n % d := by
  induction n with
  | zero => simp [boundedRemainder]
  | succ n ih =>
    rw [boundedRemainder, ih]
    have hr := Nat.mod_lt n hd
    have hm : (n+1)%d = (n%d+1)%d := by
      exact (Nat.mod_add_mod n d 1).symm
    rw [hm]
    unfold remainderTick
    split
    · rename_i h; rw [h, Nat.mod_self]
    · rename_i h; exact (Nat.mod_eq_of_lt (by omega)).symm

def safeTrial (p : Nat) : Bool :=
  1 < p && (List.range (p+1)).all (fun d =>
    if d = 0 then (!(p == 0) || d == 1 || d == p)
    else (!(boundedRemainder d p == 0) || d == 1 || d == p))

theorem safeTrial_eq (p : Nat) : safeTrial p = primeTrial p := by
  unfold safeTrial primeTrial
  congr 1
  apply congrArg ((List.range (p+1)).all)
  funext d
  by_cases h : d = 0
  · subst d; simp
  · rw [ite_eq_right h,boundedRemainderCorrect _ _ (by omega)]

def safeBoundedPrime (m : Nat) : Option Nat :=
  (List.range (2*m+1)).find? (fun p => m < p && safeTrial p)

theorem safeBoundedPrime_eq (m : Nat) : safeBoundedPrime m = boundedPrime m := by
  simp [safeBoundedPrime,boundedPrime,safeTrial_eq]

/-- Conservative count of ticks: every candidate, every divisor, with no
    short-circuit credit, at most one tick per unit of the candidate. -/
def worstRemainderTicks (m : Nat) : Nat :=
  ((List.range (2*m+1)).map (fun p => (p+1)*p)).sum

theorem sumOfNonnegativeBound (l : List Nat) (cap : Nat)
    (h : ∀ x ∈ l, x ≤ cap) : l.sum ≤ l.length*cap := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simpa [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add h1 h2

theorem cubicRemainderTicks (m : Nat) :
    worstRemainderTicks m ≤ (2*m+1)^3 := by
  have cap : ∀ p ∈ (List.range (2*m+1)).map (fun p => (p+1)*p), p ≤ (2*m+1)^2 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h := sumOfNonnegativeBound _ _ cap
  simp only [List.length_map,List.length_range] at h
  simpa [worstRemainderTicks, Nat.pow_succ, Nat.mul_comm] using h

theorem seedSizedRemainderBudget (e a m s : Nat) (hm : m ≤ s) :
    let limit := 2*(e+a+2)*(s+1)+1
    worstRemainderTicks (primeBase e a m) ≤ limit^3 ∧
    ∀ p, safeBoundedPrime (primeBase e a m) = some p → p < limit := by
  have key := Nat.le_trans (primeBaseLinear e a m)
    (Nat.mul_le_mul_left (e+a+2) (show m+1 ≤ s+1 by omega))
  have key2 := Nat.mul_le_mul_left 2 key
  rw [← Nat.mul_assoc] at key2
  constructor
  · exact Nat.le_trans (cubicRemainderTicks _) (Nat.pow_le_pow_left (by omega) 3)
  · intro p hp
    rw [safeBoundedPrime_eq] at hp
    have h := (boundedPrimeSound hp).2.1
    omega

#print axioms boundedRemainderCorrect
#print axioms safeBoundedPrime_eq
#print axioms cubicRemainderTicks
#print axioms seedSizedRemainderBudget

def nwUnary (e a : Nat) (table seed : List Bool) : List Bool :=
  match recoverParameter (seedMultiplier e a) seed.length with
  | none => []
  | some m =>
    match safeBoundedPrime (primeBase e a m) with
    | none => []
    | some p => emitWord e a m p table seed

theorem nwUnary_eq (e a : Nat) (table seed : List Bool) :
    nwUnary e a table seed = nwExecutable e a table seed := by
  unfold nwUnary nwExecutable
  cases recoverParameter (seedMultiplier e a) seed.length with
  | none => rfl
  | some m =>
    have hm := safeBoundedPrime_eq (primeBase e a m)
    cases h : boundedPrime (primeBase e a m) <;> rw [h] at hm <;> simp [h,hm]

def nwPrimeTickBudget (e a : Nat) (seed : List Bool) : Nat :=
  match recoverParameter (seedMultiplier e a) seed.length with
  | none => 0
  | some m => worstRemainderTicks (primeBase e a m)

theorem anySeedPrimeTickBudget (e a : Nat) (seed : List Bool) :
    nwPrimeTickBudget e a seed ≤ (2*(e+a+2)*(seed.length+1)+1)^3 := by
  unfold nwPrimeTickBudget
  cases h : recoverParameter (seedMultiplier e a) seed.length with
  | none => exact Nat.zero_le _
  | some m => exact (seedSizedRemainderBudget e a m seed.length (recoverParameterSound h).2).1

theorem unaryPrimeControls :
    safeBoundedPrime 0 = none ∧ safeBoundedPrime 1 = some 2 ∧
    safeBoundedPrime 16 = some 17 ∧ safeBoundedPrime 24 = some 29 := by decide

#print axioms nwUnary_eq
#print axioms anySeedPrimeTickBudget
#print axioms unaryPrimeControls
end Pilot
