/- Exact, bounded enumeration of polynomials; the algebraic root bound is separate. -/
import NWOrderedGrid

namespace Pilot

def coeffDigits (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => n % p :: coeffDigits p k (n / p)

def coeffValue (p : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + p * coeffValue p xs

theorem coeffDigitsLength (p k n : Nat) : (coeffDigits p k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [coeffDigits, ih]

theorem coeffDigitsBounded (p k n : Nat) (hp : 0 < p) :
    ∀ x ∈ coeffDigits p k n, x < p := by
  induction k generalizing n with
  | zero => simp [coeffDigits]
  | succ k ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | t
    · exact Nat.mod_lt _ hp
    · exact ih _ x t

theorem coeffDigitsExact (p k n : Nat) (hp : 0 < p) (h : n < p^k) :
    coeffValue p (coeffDigits p k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero] at h; simp [coeffDigits, coeffValue]; omega
  | succ k ih =>
    have bd : n/p < p^k :=
      (Nat.div_lt_iff_lt_mul hp).2 (by simpa only [Nat.pow_succ] using h)
    change n % p + p * coeffValue p (coeffDigits p k (n/p)) = n
    rw [ih _ bd]
    exact Nat.mod_add_div n p

theorem allBoundedVectorsAreRecovered (p : Nat) (hp : 0 < p) (xs : List Nat)
    (bounds : ∀ x ∈ xs, x < p) :
    coeffValue p xs < p^xs.length ∧ coeffDigits p xs.length (coeffValue p xs) = xs := by
  induction xs with
  | nil => simp [coeffValue, coeffDigits]
  | cons a xs ih =>
    have ha := bounds a (by simp)
    have ih := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    let v := coeffValue p xs
    have hu : v + 1 ≤ p ^ xs.length := ih.1
    have hv : a + p*v < p*(v+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    constructor
    · change a+p*v < p^(xs.length+1)
      rw [Nat.pow_succ, Nat.mul_comm (p^xs.length) p]
      exact Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_left p hu)
    · change (a+p*v)%p :: coeffDigits p xs.length ((a+p*v)/p) = a :: xs
      have hm : (a+p*v)%p = a := by
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]
      have hdiv : (a+p*v)/p = v := by
        have h := Nat.mod_add_div (a+p*v) p
        rw [hm] at h
        exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
      rw [hm,hdiv,ih.2]

def coefficientCatalogue (p k n : Nat) : List (List Nat) :=
  (List.range n).map (coeffDigits p k)

theorem coefficientCatalogueNodup (p k n : Nat) (hp : 0 < p) (size : n ≤ p^k) :
    (coefficientCatalogue p k n).Nodup := by
  unfold coefficientCatalogue
  apply nodupMapOn _ _ List.nodup_range
  intro i hi j hj hh
  have ei := coeffDigitsExact p k i hp (Nat.lt_of_lt_of_le (List.mem_range.mp hi) size)
  have ej := coeffDigitsExact p k j hp (Nat.lt_of_lt_of_le (List.mem_range.mp hj) size)
  rw [hh,ej] at ei
  exact ei.symm

def evalHornerMod (p x : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (a + x * evalHornerMod p x as) % p

theorem evalHornerBound (p x : Nat) (coeffs : List Nat) (hp : 0 < p) :
    evalHornerMod p x coeffs < p := by
  cases coeffs with
  | nil => exact hp
  | cons a cs => exact Nat.mod_lt _ hp

def evalHornerNat (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + x * evalHornerNat x as

theorem evalHornerModCorrect (p x : Nat) (coeffs : List Nat) :
    evalHornerMod p x coeffs = evalHornerNat x coeffs % p := by
  induction coeffs with
  | nil => simp [evalHornerMod, evalHornerNat]
  | cons a cs ih =>
    simp only [evalHornerMod, evalHornerNat, ih]
    conv => lhs; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod]

#print axioms coeffDigitsExact
#print axioms allBoundedVectorsAreRecovered
#print axioms coefficientCatalogueNodup
#print axioms evalHornerModCorrect

theorem hornerIntermediateSmall (p x a : Nat) (cs : List Nat)
    (hx : x < p) (ha : a < p) : a + x * evalHornerMod p x cs < p^2 := by
  let v := evalHornerMod p x cs
  have hb : v < p := evalHornerBound p x cs (by omega)
  have mp : x * v ≤ (p-1)*p :=
    Nat.mul_le_mul (by omega) (by omega)
  have h : p * (p-1) + p = p*p := by
    have e : p-1+1 = p := by omega
    have e' := congrArg (p * ·) e
    simpa only [Nat.mul_add, Nat.mul_one] using e'
  rw [Nat.pow_two]
  change a + x*v < p*p
  calc
    a + x*v ≤ a + (p-1)*p := Nat.add_le_add_left mp a
    _ < p + (p-1)*p := Nat.add_lt_add_right ha _
    _ = p*p := by simpa [Nat.add_comm, Nat.mul_comm] using h

def fieldColumns (p rows : Nat) (coeffs : List Nat) : List Nat :=
  (List.range rows).map (fun i => evalHornerMod p i coeffs)

theorem gridOverlapAsEvaluationAgreement (p rows : Nat) (a b : List Nat) (hp : 0 < p) :
    marked (List.zipWith (· && ·) (gridMask p (fieldColumns p rows a))
                                (gridMask p (fieldColumns p rows b))) =
      (List.range rows).countP (fun i => evalHornerMod p i a == evalHornerMod p i b) := by
  rw [gridOverlapCountsMatchingRows _ _ _ (by simp [fieldColumns]) (by
    intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact evalHornerBound p i a hp)]
  unfold fieldColumns
  generalize List.range rows = ls
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.countP_cons, id_eq, ih]

#print axioms hornerIntermediateSmall
#print axioms gridOverlapAsEvaluationAgreement

/-- The mask intersection inherits any cardinality bound on a list
    containing the images of all rows where the evaluations agree. -/
theorem boundGridOverlapByRootList {α : Type} (p rows : Nat) (a b : List Nat)
    (hp : 0 < p) (index : Nat → α) (roots : List α)
    (inj : ∀ i j, i < rows → j < rows → index i = index j → i=j)
    (capture : ∀ i < rows, evalHornerMod p i a = evalHornerMod p i b → index i ∈ roots) :
    marked (List.zipWith (· && ·) (gridMask p (fieldColumns p rows a))
                                (gridMask p (fieldColumns p rows b))) ≤ roots.length := by
  rw [gridOverlapAsEvaluationAgreement p rows a b hp]
  let good := (List.range rows).filter (fun i => evalHornerMod p i a == evalHornerMod p i b)
  have goodLen : good.length = (List.range rows).countP
      (fun i => evalHornerMod p i a == evalHornerMod p i b) := List.countP_eq_length_filter.symm
  rw [← goodLen]
  have hgood : good.Nodup := List.nodup_range.filter _
  have mapped : (good.map index).Nodup := nodupMapOn good index hgood (by
    intro i hi j hj eq
    exact inj i j (List.mem_range.mp (List.mem_filter.mp hi).1)
      (List.mem_range.mp (List.mem_filter.mp hj).1) eq)
  have subset : ∀ x ∈ good.map index, x ∈ roots := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨rng,agree⟩ := List.mem_filter.mp hi
    exact capture i (List.mem_range.mp rng) (beq_iff_eq.mp agree)
  have h := mapped.length_le_of_subset subset
  simpa only [List.length_map] using h

/-- Modulo a composite, the field hypothesis cannot be deleted:
    the degree-one polynomial 2X vanishes at both 0 and 2 modulo 4. -/
theorem compositeBreaksDegreeOne : ([0,2] : List Nat) ≠ [0,0] ∧
    (List.range 4).countP (fun i =>
      evalHornerMod 4 i [0,2] == evalHornerMod 4 i [0,0]) = 2 := by decide

#print axioms boundGridOverlapByRootList
#print axioms compositeBreaksDegreeOne
end Pilot
