import NWSyntheticRoot
import NWQuadraticParams

namespace Pilot

def PrimeByDivisors (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p

theorem primeCancelNat (p a b : Nat) (prime : PrimeByDivisors p)
    (product : p ∣ a*b) (notLeft : ¬ p ∣ a) : p ∣ b := by
  have one : p.gcd a = 1 := by
    rcases prime.2 _ (Nat.gcd_dvd_left p a) with h | h
    · exact h
    · have hdiv := Nat.gcd_dvd_right p a
      rw [h] at hdiv
      exact False.elim (notLeft hdiv)
  have same := Nat.gcd_mul_right_right_of_gcd_eq_one (k := b) one
  rw [Nat.gcd_eq_left product] at same
  have h := Nat.gcd_dvd_right p b
  rw [← same] at h
  exact h

theorem primeCancelInt (p : Nat) (a b : Int) (prime : PrimeByDivisors p)
    (product : (p:Int) ∣ a*b) (notLeft : ¬ (p:Int) ∣ a) : (p:Int) ∣ b := by
  have ht := Int.natAbs_dvd_natAbs.mpr product
  change p ∣ (a*b).natAbs at ht
  rw [Int.natAbs_mul] at ht
  have no : ¬ p ∣ a.natAbs := by
    intro h
    apply notLeft
    exact Int.natAbs_dvd_natAbs.mp h
  exact Int.natAbs_dvd_natAbs.mp (primeCancelNat p a.natAbs b.natAbs prime ht no)

def primeTrial (p : Nat) : Bool :=
  1 < p && (List.range (p+1)).all (fun d => !(p % d == 0) || d == 1 || d == p)

theorem primeTrialCorrect (p : Nat) : primeTrial p = true ↔ PrimeByDivisors p := by
  simp only [primeTrial, PrimeByDivisors, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d div
    have bd : d ≤ p := Nat.le_of_dvd (by omega) ((Nat.dvd_iff_mod_eq_zero).2 div)
    rcases h d (Nat.lt_succ_of_le bd) with (no | one) | same
    · contradiction
    · exact Or.inl one
    · exact Or.inr same
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d _
    by_cases div : p % d = 0
    · rcases h d div with one | same
      · exact Or.inl (Or.inr one)
      · exact Or.inr same
    · exact Or.inl (Or.inl div)

def boundedPrime (m : Nat) : Option Nat :=
  (List.range (2*m+1)).find? (fun p => m < p && primeTrial p)

theorem boundedPrimeSound {m p : Nat} (h : boundedPrime m = some p) :
    m < p ∧ p ≤ 2*m ∧ PrimeByDivisors p := by
  have h' := List.find?_some h
  have mem := List.mem_range.mp (List.mem_of_find?_eq_some h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, primeTrialCorrect] at h'
  exact ⟨h'.1, by omega, h'.2⟩

theorem boundedPrimeComplete (m : Nat) (h : ∃ p, m < p ∧ p ≤ 2*m ∧ PrimeByDivisors p) :
    ∃ p, boundedPrime m = some p := by
  obtain ⟨p,low,hi,pp⟩ := h
  have found :
      ((List.range (2*m+1)).find? (fun p => m < p && primeTrial p)).isSome = true := by
    apply List.find?_isSome.2
    exact ⟨p,List.mem_range.2 (by omega),by simp [low, (primeTrialCorrect p).2 pp]⟩
  have h : (boundedPrime m).isSome = true := found
  cases e : boundedPrime m with
  | none => rw [e] at h; contradiction
  | some p => exact ⟨p,rfl⟩

theorem primePolynomialGridOverlap (p rows : Nat) (a b : List Nat)
    (pp : PrimeByDivisors p) (hrows : rows ≤ p)
    (ha : ∀ x ∈ a, x < p) (hb : ∀ x ∈ b, x < p)
    (width : a.length = b.length) (diff : a ≠ b) :
    marked (List.zipWith (· && ·) (gridMask p (fieldColumns p rows a))
                                (gridMask p (fieldColumns p rows b))) ≤ a.length-1 :=
  distinctPolynomialGridOverlap p rows a b (by have h:=pp.1; omega) hrows
    (fun x y h notLeft => primeCancelInt p x y pp h notLeft) ha hb width diff

#print axioms primeCancelInt
#print axioms primeTrialCorrect
#print axioms boundedPrimeSound
#print axioms boundedPrimeComplete
#print axioms primePolynomialGridOverlap


def numberedMask (p rows width index : Nat) : List Bool :=
  gridMask p (fieldColumns p rows (coeffDigits p width index))

theorem numberedMaskShape (p rows width index : Nat) (pp : PrimeByDivisors p) :
    (numberedMask p rows width index).length = rows*p ∧
      marked (numberedMask p rows width index) = rows := by
  have hp : 0 < p := by have h := pp.1; omega
  have len : (fieldColumns p rows (coeffDigits p width index)).length = rows := by
    simp [fieldColumns]
  unfold numberedMask
  constructor
  · rw [gridMaskLength, len]
  · rw [gridArity, len]
    intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact evalHornerBound p i _ hp

theorem numberedMaskOverlap (p rows width i j : Nat) (pp : PrimeByDivisors p)
    (hrows : rows ≤ p) (hi : i < p^width) (hj : j < p^width) (different : i ≠ j) :
    marked (List.zipWith (· && ·) (numberedMask p rows width i)
                                (numberedMask p rows width j)) ≤ width-1 := by
  have hp : 0 < p := by have h := pp.1; omega
  have diff : coeffDigits p width i ≠ coeffDigits p width j := by
    intro h
    have e := congrArg (coeffValue p) h
    rw [coeffDigitsExact p width i hp hi, coeffDigitsExact p width j hp hj] at e
    exact different e
  have overlap := primePolynomialGridOverlap p rows _ _ pp hrows
    (coeffDigitsBounded p width i hp) (coeffDigitsBounded p width j hp)
    (by rw [coeffDigitsLength, coeffDigitsLength]) diff
  simpa only [numberedMask, coeffDigitsLength] using overlap

theorem boundedSearchControls :
    boundedPrime 0 = none ∧ boundedPrime 1 = some 2 ∧ boundedPrime 24 = some 29 ∧
      (numberedMask 5 4 3 12).length = 20 ∧ marked (numberedMask 5 4 3 12) = 4 := by decide

#print axioms numberedMaskShape
#print axioms numberedMaskOverlap
#print axioms boundedSearchControls


def padMask (n : Nat) (m : List Bool) : List Bool :=
  m ++ List.replicate (n-m.length) false

theorem padMaskLength (n : Nat) (m : List Bool) (bound : m.length ≤ n) :
    (padMask n m).length = n := by
  simp [padMask]
  omega

theorem padMaskArity (n : Nat) (m : List Bool) :
    marked (padMask n m) = marked m := by
  simp [padMask, marked, List.countP_append]

theorem padMaskIntersection (n : Nat) (m1 m2 : List Bool) (h : m1.length = m2.length) :
    marked (List.zipWith (· && ·) (padMask n m1) (padMask n m2)) =
      marked (List.zipWith (· && ·) m1 m2) := by
  unfold padMask
  rw [List.zipWith_append h]
  have app (a b : List Bool) : marked (a++b) = marked a + marked b := List.countP_append
  rw [app, zeroLeftOverlap, Nat.add_zero]

def parameterMask (e a m p i : Nat) : List Bool :=
  let rows := e*(m+1)
  let d := seedMultiplier e a
  padMask (d*(m*m+1)) (numberedMask p rows (2*a+1) i)

theorem finiteC3DesignGivenPrimeWindow (e a m : Nat)
    (existsPrime : ∃ p, primeBase e a m < p ∧ p ≤ 2*primeBase e a m ∧ PrimeByDivisors p) :
    ∃ p, boundedPrime (primeBase e a m) = some p ∧
      (∀ i, (parameterMask e a m p i).length = seedMultiplier e a*(m*m+1) ∧
            marked (parameterMask e a m p i) = e*(m+1)) ∧
      (∀ i j, i < (m*m)^a+a → j < (m*m)^a+a → i ≠ j →
        marked (List.zipWith (· && ·) (parameterMask e a m p i)
                                    (parameterMask e a m p j)) ≤ 2*a) := by
  obtain ⟨p,hp⟩ := boundedPrimeComplete _ existsPrime
  obtain ⟨low,high,pp⟩ := boundedPrimeSound hp
  have rowBound : e*(m+1) ≤ p := by
    have hh := Nat.le_max_left (e*(m+1)) (m+a+2)
    change max _ _ < p at low
    omega
  have indexBound : (m*m)^a+a ≤ p^(2*a+1) := by
    have hh := Nat.le_max_right (e*(m+1)) (m+a+2)
    change max _ _ < p at low
    exact outputFitsPolynomialCatalogue p a m (by omega)
  have lengthBound : e*(m+1)*p ≤ seedMultiplier e a*(m*m+1) :=
    Nat.le_trans (Nat.mul_le_mul_right p rowBound) (primeSquareFitsExactSeed e a m p high)
  refine ⟨p,hp,?_,?_⟩
  · intro i
    have shape := numberedMaskShape p (e*(m+1)) (2*a+1) i pp
    unfold parameterMask
    exact ⟨padMaskLength _ _ (by rw [shape.1]; exact lengthBound),
      (padMaskArity _ _).trans shape.2⟩
  · intro i j hi hj ne
    have il := (numberedMaskShape p (e*(m+1)) (2*a+1) i pp).1
    have jl := (numberedMaskShape p (e*(m+1)) (2*a+1) j pp).1
    unfold parameterMask
    rw [padMaskIntersection _ _ _ (il.trans jl.symm)]
    have vv := numberedMaskOverlap p (e*(m+1)) (2*a+1) i j pp rowBound
      (Nat.lt_of_lt_of_le hi indexBound) (Nat.lt_of_lt_of_le hj indexBound) ne
    omega

#print axioms finiteC3DesignGivenPrimeWindow
end Pilot
