/- Self-authored native precheck: no OpenGoat source compiled. -/
namespace Pilot

def scanParity {α : Type} (keep : Bool) : List α → List α
  | [] => []
  | x :: xs => if keep then x :: scanParity false xs else scanParity true xs

theorem scanParityLength {α : Type} (xs : List α) (keep : Bool) :
    (scanParity keep xs).length ≤ xs.length := by
  induction xs generalizing keep with
  | nil => simp [scanParity]
  | cons x xs ih =>
    cases keep <;> simp [scanParity]
    · have h := ih true
      omega
    · exact ih false

def stride₂ {α : Type} (xs : List α) (p : Bool) : List α := scanParity (!p) xs

def bitOffset (p : Bool) : Nat := if p then 1 else 0

theorem scanEvenGet {α : Type} (xs : List α) (i : Nat) :
    (scanParity true xs)[i]? = xs[2*i]? := by
  induction xs using List.brecOn generalizing i with
  | _ xs ih =>
    cases xs with
    | nil => rfl
    | cons h t =>
      cases t with
      | nil =>
        cases i <;> rfl
      | cons h' t =>
        cases i with
        | zero => rfl
        | succ i =>
          have recStep : (scanParity true t)[i]? = t[2*i]? := ih.2.1 _
          rw [show 2*(i+1) = 2*i+1+1 by omega]
          simpa [scanParity] using recStep

theorem strideGet {α : Type} (xs : List α) (p : Bool) (i : Nat) :
    (stride₂ xs p)[i]? = xs[2*i+bitOffset p]? := by
  cases p with
  | false => simpa [stride₂, bitOffset] using scanEvenGet xs i
  | true =>
    cases xs with
    | nil => rfl
    | cons h t => simpa [stride₂, bitOffset, scanParity] using scanEvenGet t i

theorem strideLength {α : Type} (xs : List α) (p : Bool) :
    (stride₂ xs p).length ≤ xs.length := scanParityLength xs _

def addressValue : List Bool → Nat
  | [] => 0
  | x :: xs => 2 * addressValue xs + bitOffset x

def lookupByFilter {α : Type} (d : α) : List Bool → List α → α
  | [], table => table.headD d
  | b :: rest, table => lookupByFilter d rest (stride₂ table b)

theorem lookupByFilterCorrect {α : Type} (d : α) (address : List Bool) (table : List α) :
    lookupByFilter d address table = table.getD (addressValue address) d := by
  induction address generalizing table with
  | nil => cases table <;> rfl
  | cons b rest ih =>
    rw [lookupByFilter, ih, addressValue]
    simp only [List.getD_eq_getElem?_getD, strideGet]

def popStride {α : Type} (a : List Bool) (t : List α) : List Bool × List α :=
  match a with
  | [] => ([],t)
  | b :: bs => (bs, stride₂ t b)

theorem popStridePackingBound {α : Type} (a : List Bool) (t : List α) (size : Nat)
    (nonempty : a ≠ []) (payload : 2*a.length + t.length ≤ size) :
    2*(popStride a t).1.length + (popStride a t).2.length + 1 ≤ size := by
  cases a with
  | nil => contradiction
  | cons b bs =>
    have len := strideLength t b
    simp only [popStride, List.length_cons] at payload ⊢
    omega

theorem absorbingPop {α : Type} (t : List α) : popStride [] t = ([],t) := rfl

#print axioms strideGet
#print axioms lookupByFilterCorrect
#print axioms popStridePackingBound


def lookupRounds {α : Type} : Nat → List Bool × List α → List Bool × List α
  | 0, s => s
  | k+1, s => lookupRounds k (popStride s.1 s.2)

theorem enoughLookupRounds {α : Type} (d : α) (a : List Bool) (t : List α)
    (fuel : Nat) (enough : a.length ≤ fuel) :
    (lookupRounds fuel (a,t)).1 = [] ∧
      (lookupRounds fuel (a,t)).2.headD d = lookupByFilter d a t := by
  induction fuel generalizing a t with
  | zero =>
    cases a with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs => simp at enough
  | succ k ih =>
    cases a with
    | nil => exact ih [] t (Nat.zero_le _)
    | cons b bs =>
      have h : bs.length ≤ k := by simpa using enough
      exact ih bs (stride₂ t b) h

section Packed
variable (pack : List Bool → List Bool → List Bool)
variable (unpack : List Bool → List Bool × List Bool)

def packedLookupStep (s : List Bool) : List Bool :=
  let (a,t) := unpack s
  match a with
  | [] => s
  | b :: rest => pack rest (stride₂ t b)

theorem packedLookupStepNonGrowing
    (packLen : ∀ a t, (pack a t).length = 2*a.length + t.length + 1)
    (unpackLen : ∀ s, 2*(unpack s).1.length + (unpack s).2.length ≤ s.length) :
    ∀ s, (packedLookupStep pack unpack s).length ≤ s.length := by
  intro s
  cases e : unpack s with
  | mk a t =>
    have h := unpackLen s
    rw [e] at h
    unfold packedLookupStep
    rw [e]
    cases a with
    | nil => exact Nat.le_refl _
    | cons b bs =>
      simp only [packLen]
      exact popStridePackingBound (b::bs) t s.length (by simp) h

def wordRounds (step : List Bool → List Bool) : Nat → List Bool → List Bool
  | 0, s => s
  | k+1, s => wordRounds step k (step s)

theorem packedIterationMatches (roundtrip : ∀ a t, unpack (pack a t) = (a,t))
    (fuel : Nat) (a t : List Bool) :
    unpack (wordRounds (packedLookupStep pack unpack) fuel (pack a t)) =
      lookupRounds fuel (a,t) := by
  induction fuel generalizing a t with
  | zero => exact roundtrip a t
  | succ k ih =>
    simp only [wordRounds, packedLookupStep, roundtrip, lookupRounds]
    cases a with
    | nil => exact ih [] t
    | cons b bs => exact ih bs (stride₂ t b)

theorem packedBoundedLookup (roundtrip : ∀ a t, unpack (pack a t) = (a,t))
    (packLen : ∀ a t, (pack a t).length = 2*a.length + t.length + 1) (a t : List Bool) :
    let s := pack a t
    let final := unpack (wordRounds (packedLookupStep pack unpack) s.length s)
    final.2.headD false = t.getD (addressValue a) false := by
  dsimp only
  rw [packedIterationMatches pack unpack roundtrip]
  have ample : a.length ≤ (pack a t).length := by rw [packLen]; omega
  rw [(enoughLookupRounds false a t _ ample).2, lookupByFilterCorrect]
end Packed

#print axioms packedLookupStepNonGrowing
#print axioms packedBoundedLookup
end Pilot
