import NWUnaryPrime
namespace Pilot

abbrev UnaryStacks := List Unit × List Unit

def refillUnary : List Unit → List Unit → List Unit × Nat
  | [], dest => (dest, 0)
  | _ :: src, dest =>
    let r := refillUnary src (() :: dest)
    (r.1, r.2+1)

theorem refillUnary_size (src dest : List Unit) :
    (refillUnary src dest).1.length = src.length+dest.length ∧
    (refillUnary src dest).2 = src.length := by
  induction src generalizing dest with
  | nil => simp [refillUnary]
  | cons _ src ih =>
    obtain ⟨hl, hc⟩ := ih (() :: dest)
    simp only [refillUnary, List.length_cons] at hl hc ⊢
    exact ⟨by omega, by omega⟩

/-- Two unary stacks. Checking whether the remaining stack is empty or a
singleton only inspects the first two cells. A reset transfers the spent stack. -/
def stackRemainderTick (s : UnaryStacks) : UnaryStacks × Nat :=
  match s.2 with
  | [] => (s, 0)
  | [_] =>
    let r := refillUnary s.1 [()]
    (([],r.1), r.2+1)
  | _ :: b :: rem => ((() :: s.1,b :: rem),1)

def StacksValid (d : Nat) (s : UnaryStacks) : Prop :=
  s.1.length+s.2.length = d ∧ 0 < s.2.length

theorem stackTickCorrect (d : Nat) (s : UnaryStacks) (hs : StacksValid d s) :
    let r := stackRemainderTick s
    StacksValid d r.1 ∧
    r.1.1.length = remainderTick d s.1.length ∧
    r.2 + r.1.1.length ≤ 2+s.1.length := by
  obtain ⟨u,v⟩ := s
  change u.length+v.length = d ∧ 0 < v.length at hs
  cases v with
  | nil => simp at hs
  | cons a v =>
    cases v with
    | nil =>
      obtain ⟨hl,hc⟩ := refillUnary_size u [()]
      have h : u.length+1 = d := by simpa using hs.1
      simp only [stackRemainderTick,remainderTick,h,ite_true,StacksValid,List.length_nil,
        Nat.zero_add,Nat.add_zero,hl,hc,List.length_cons]
      exact ⟨⟨True.intro, by omega⟩, True.intro, by omega⟩
    | cons b tail =>
      have h : u.length+1 ≠ d := by simp at hs; omega
      simp only [stackRemainderTick,remainderTick,h,ite_false,StacksValid,List.length_cons]
      simp only [List.length_cons] at hs
      exact ⟨⟨by have hh := hs.1; omega, by omega⟩, True.intro, by omega⟩

def stackRun : Nat → UnaryStacks → UnaryStacks × Nat
  | 0, s => (s,0)
  | n+1, s =>
    let r := stackRun n s
    let t := stackRemainderTick r.1
    (t.1,r.2+t.2)

theorem stackRunInvariant (d n : Nat) (s : UnaryStacks) (hs : StacksValid d s) :
    let r := stackRun n s
    StacksValid d r.1 ∧ r.2+r.1.1.length ≤ 2*n+s.1.length := by
  induction n with
  | zero => simp [stackRun,hs]
  | succ n ih =>
    obtain ⟨hv,hcost⟩ := ih
    obtain ⟨hv',_,hcost'⟩ := stackTickCorrect d (stackRun n s).1 hv
    exact ⟨hv', by
      change (stackRun n s).2 + (stackRemainderTick (stackRun n s).1).2 +
        (stackRemainderTick (stackRun n s).1).1.1.length ≤ 2*(n+1)+s.1.length
      omega⟩

theorem stackRemainderExact (d n : Nat) (hd : 0 < d) :
    let s : UnaryStacks := ([],List.replicate d ())
    (stackRun n s).1.1.length = n%d ∧ (stackRun n s).2 ≤ 2*n := by
  let s : UnaryStacks := ([],List.replicate d ())
  have hs : StacksValid d s := by simp [StacksValid,s,hd]
  constructor
  · rw [← boundedRemainderCorrect d n hd]
    change (stackRun n s).1.1.length = _
    induction n with
    | zero => rfl
    | succ n ih =>
      have hv := (stackRunInvariant d n s hs).1
      have ht := (stackTickCorrect d (stackRun n s).1 hv).2.1
      rw [ih] at ht
      exact ht
  · have hc := (stackRunInvariant d n s hs).2
    have hz : s.1.length = 0 := rfl
    rw [hz] at hc
    change (stackRun n s).2 ≤ 2*n
    omega

#print axioms stackTickCorrect
#print axioms stackRunInvariant
#print axioms stackRemainderExact

def accountedModulo (p d : Nat) : Nat :=
  if d = 0 then 0 else d + (stackRun p ([],List.replicate d ())).2

theorem accountedModuloBound (p d : Nat) (hd : d ≤ p) :
    accountedModulo p d ≤ 3*p := by
  by_cases z : d = 0
  · simp [accountedModulo,z]
  · have h := (stackRemainderExact d p (by omega)).2
    unfold accountedModulo
    rw [ite_eq_right z]
    omega

def trialStackBudget (m : Nat) : Nat :=
  ((List.range (2*m+1)).map (fun p =>
    ((List.range (p+1)).map (fun d => accountedModulo p d)).sum)).sum

theorem stackBudgetAllCandidates (m : Nat) :
    trialStackBudget m ≤ 3*(2*m+1)^3 := by
  let L := 2*m+1
  have hc : ∀ s ∈ (List.range L).map (fun p =>
    ((List.range (p+1)).map (fun d => accountedModulo p d)).sum), s ≤ 3*L^2 := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    have pr := List.mem_range.mp hp
    have each : ∀ v ∈ (List.range (p+1)).map (accountedModulo p), v ≤ 3*p := by
      intro v hv
      obtain ⟨d,hdr,rfl⟩ := List.mem_map.mp hv
      exact accountedModuloBound p d (Nat.le_of_lt_succ (List.mem_range.mp hdr))
    have sum := sumOfNonnegativeBound _ _ each
    simp only [List.length_map,List.length_range] at sum
    apply Nat.le_trans sum
    rw [Nat.pow_two]
    have h := Nat.mul_le_mul (show p+1 ≤ L by omega) (show 3*p ≤ 3*L by omega)
    rw [show 3*(L*L) = L*(3*L) by ac_rfl]
    exact h
  have h := sumOfNonnegativeBound _ _ hc
  simp only [List.length_map,List.length_range] at h
  change _ ≤ 3*L^3
  rw [show 3*L^3 = L*(3*L^2) by rw [Nat.pow_succ]; ac_rfl]
  exact h

theorem stackExample : (stackRun 10 ([],List.replicate 3 ())).1.1.length = 1 ∧
    (stackRun 10 ([],List.replicate 3 ())).2 = 16 := by decide

#print axioms stackBudgetAllCandidates
#print axioms stackExample
end Pilot
