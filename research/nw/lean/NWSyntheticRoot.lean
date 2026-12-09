/- Root bound for a modular integral domain, with product cancellation
   given explicitly. No Mathlib proof packs are required. -/
import NWCoefficientCatalogue

namespace Pilot

def intPoly (x : Int) : List Int → Int
  | [] => 0
  | a :: cs => a + x * intPoly x cs

def synthetic (r : Int) : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: cs => intPoly r (b::cs) :: synthetic r (b::cs)

theorem syntheticLength (r : Int) (cs : List Int) :
    (synthetic r cs).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [synthetic, List.length_cons] at *
      omega

theorem syntheticFactor (r x : Int) (cs : List Int) :
    intPoly x cs - intPoly r cs = (x-r) * intPoly x (synthetic r cs) := by
  induction cs with
  | nil => simp [intPoly, synthetic]
  | cons a t ih =>
    cases t with
    | nil => simp [intPoly, synthetic]
    | cons b ts =>
      let y := intPoly x (b::ts)
      let z := intPoly r (b::ts)
      let q := intPoly x (synthetic r (b::ts))
      change y - z = (x-r)*q at ih
      change a + x*y - (a+r*z) = (x-r)*(z+x*q)
      have hy : y = z+(x-r)*q := by omega
      rw [hy, Int.mul_add, Int.mul_add, Int.sub_mul x r z]
      have h : x * ((x-r)*q) = (x-r)*(x*q) := by ac_rfl
      rw [h]
      omega

theorem syntheticPreservesLast (r : Int) (cs : List Int) (h : 2 ≤ cs.length) :
    (synthetic r cs).getLast? = cs.getLast? := by
  induction cs with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      cases t with
      | nil => simp [synthetic, intPoly]
      | cons c t =>
        have ih := ih (by simp)
        simpa [synthetic] using ih

theorem modularRootCount
    (p : Int)
    (cancel : ∀ a b : Int, p ∣ a*b → ¬ p ∣ a → p ∣ b)
    (cs : List Int) (lead : Int) (last : cs.getLast? = some lead) (leadNonzero : ¬ p ∣ lead)
    (roots : List Int) (nodup : roots.Nodup)
    (distinct : ∀ a b, a ∈ roots → b ∈ roots → a ≠ b → ¬ p ∣ a-b)
    (vanish : ∀ r ∈ roots, p ∣ intPoly r cs) :
    roots.length ≤ cs.length - 1 := by
  induction roots generalizing cs lead with
  | nil => simp
  | cons root rest ih =>
    have rootZero := vanish root (by simp)
    have lengthTwo : 2 ≤ cs.length := by
      cases cs with
      | nil => simp at last
      | cons a tail =>
        cases tail with
        | nil =>
          have he : a = lead := by simpa using last
          have hd : p ∣ a := by simpa [intPoly] using rootZero
          exact (leadNonzero (he ▸ hd)).elim
        | cons b t => simp
    have reachRoot (r : Int) (hr : r ∈ rest) : p ∣ intPoly r (synthetic root cs) := by
      have hd : p ∣ intPoly r cs - intPoly root cs :=
        Int.dvd_sub (vanish r (List.mem_cons_of_mem _ hr)) rootZero
      rw [syntheticFactor] at hd
      have hneq : r ≠ root := by
        intro he
        subst r
        exact (List.nodup_cons.mp nodup).1 hr
      have split := distinct r root (List.mem_cons_of_mem _ hr) (by simp) hneq
      exact cancel _ _ hd split
    have count := ih (synthetic root cs) lead ((syntheticPreservesLast _ _ lengthTwo).trans last)
      leadNonzero (List.nodup_cons.mp nodup).2
      (fun a b ha hb hn => distinct a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hn)
      reachRoot
    rw [syntheticLength] at count
    simp only [List.length_cons]
    omega

#print axioms syntheticFactor
#print axioms syntheticPreservesLast
#print axioms modularRootCount


theorem smallSignedDifferenceNotDivisible (p a b : Int) (ha0 : 0 ≤ a) (hap : a < p)
    (hb0 : 0 ≤ b) (hbp : b < p) (different : a ≠ b) : ¬ p ∣ a-b := by
  intro h
  have em := Int.dvd_iff_emod_eq_zero.mp h
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr em
  rw [Int.emod_eq_of_lt ha0 hap, Int.emod_eq_of_lt hb0 hbp] at eq
  exact different eq

def trimZeros : List Int → List Int
  | [] => []
  | a :: cs =>
    match trimZeros cs with
    | [] => if a = 0 then [] else [a]
    | b :: bs => a :: b :: bs

theorem trimEvaluation (x : Int) (cs : List Int) : intPoly x (trimZeros cs) = intPoly x cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [trimZeros]
    cases h : trimZeros cs with
    | nil =>
      rw [h] at ih
      change 0 = intPoly x cs at ih
      rw [intPoly, ← ih]
      by_cases ha : a = 0 <;> simp [ha, intPoly]
    | cons b bs =>
      rw [h] at ih
      change a + x * intPoly x (b::bs) = a + x * intPoly x cs
      rw [ih]

theorem trimLeadingCoefficient (cs : List Int) (nonzero : ∃ a ∈ cs, a ≠ 0) :
    ∃ a, (trimZeros cs).getLast? = some a ∧ a ∈ cs ∧ a ≠ 0 := by
  induction cs with
  | nil => simp at nonzero
  | cons a cs ih =>
    by_cases tail : ∃ b ∈ cs, b ≠ 0
    · obtain ⟨b,hb,hm,hn⟩ := ih tail
      rw [trimZeros]
      cases h : trimZeros cs with
      | nil => simp [h] at hb
      | cons c t =>
        rw [h] at hb
        refine ⟨b, ?_, List.mem_cons_of_mem _ hm, hn⟩
        simp [List.getLast?_cons, hb]
    · have tz : trimZeros cs = [] := by
        cases h : trimZeros cs with
        | nil => rfl
        | cons b bs =>
          -- If all coefficients are zero a structural induction suffices.
          have allz : ∀ b ∈ cs, b = 0 := fun b hb => Classical.not_not.mp (fun hn => tail ⟨b,hb,hn⟩)
          have helper (xs : List Int) (hz : ∀ b ∈ xs, b=0) : trimZeros xs = [] := by
            induction xs with
            | nil => rfl
            | cons x ys ih =>
              rw [trimZeros, ih (fun b hb => hz b (List.mem_cons_of_mem _ hb))]
              simp [hz x (by simp)]
          simpa only [h] using helper cs allz
      have ha : a ≠ 0 := by
        obtain ⟨b,hb,hn⟩ := nonzero
        rcases List.mem_cons.mp hb with rfl | m
        · exact hn
        · exact False.elim (tail ⟨b,m,hn⟩)
      simp [trimZeros, tz, ha]

theorem trimLength (cs : List Int) : (trimZeros cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [trimZeros]
  | cons a cs ih =>
    rw [trimZeros]
    cases h : trimZeros cs with
    | nil => by_cases hz : a = 0 <;> simp [hz]
    | cons b bs =>
      rw [h] at ih
      simp only [List.length_cons] at *
      omega

#print axioms smallSignedDifferenceNotDivisible
#print axioms trimEvaluation
#print axioms trimLeadingCoefficient


def signedCoeffDiff (a b : List Nat) : List Int :=
  List.zipWith (fun (x y : Nat) => (x:Int)-(y:Int)) a b

theorem signedCoeffDiffValue (a b : List Nat) (x : Nat) (width : a.length = b.length) :
    intPoly (x:Int) (signedCoeffDiff a b) =
      (evalHornerNat x a : Int) - (evalHornerNat x b : Int) := by
  induction a generalizing b with
  | nil => cases b <;> simp [signedCoeffDiff, intPoly, evalHornerNat] at *
  | cons u us ih =>
    cases b with
    | nil => simp at width
    | cons v vs =>
      simp only [signedCoeffDiff, List.zipWith_cons_cons, intPoly, evalHornerNat]
      have ht : us.length = vs.length := by simpa using width
      change (u:Int)-(v:Int)+(x:Int)*intPoly (x:Int) (signedCoeffDiff us vs) = _
      rw [ih vs ht]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_sub]
      omega

theorem signedDiffNonzero (a b : List Nat) (width : a.length = b.length)
    (diff : a ≠ b) : ∃ c ∈ signedCoeffDiff a b, c ≠ 0 := by
  induction a generalizing b with
  | nil => cases b <;> simp at *
  | cons u us ih =>
    cases b with
    | nil => simp at width
    | cons v vs =>
      by_cases huv : u = v
      · subst v
        have hwidth : us.length = vs.length := by simpa using width
        have hdiff : us ≠ vs := by intro h; exact diff (by rw [h])
        obtain ⟨c,hc,hn⟩ := ih vs hwidth hdiff
        exact ⟨c,List.mem_cons_of_mem _ hc,hn⟩
      · refine ⟨(u:Int)-(v:Int),by simp [signedCoeffDiff],?_⟩
        omega

theorem diffMemberOrigin (a b : List Nat) (c : Int) (h : c ∈ signedCoeffDiff a b) :
    ∃ x ∈ a, ∃ y ∈ b, c = (x:Int) - (y:Int) := by
  induction a generalizing b with
  | nil => simp [signedCoeffDiff] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [signedCoeffDiff] at h
    | cons y ys =>
      change c ∈ ((x:Int)-(y:Int)) :: signedCoeffDiff xs ys at h
      rcases List.mem_cons.mp h with hc | h
      · exact ⟨x,by simp,y,by simp,hc⟩
      · obtain ⟨u,hu,v,hv,he⟩ := ih ys h
        exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,he⟩

theorem distinctPolynomialGridOverlap
    (p rows : Nat) (a b : List Nat) (hp : 0 < p) (hrows : rows ≤ p)
    (cancel : ∀ x y : Int, (p:Int) ∣ x*y → ¬ (p:Int) ∣ x → (p:Int) ∣ y)
    (ha : ∀ x ∈ a, x < p) (hb : ∀ x ∈ b, x < p)
    (width : a.length = b.length) (diff : a ≠ b) :
    marked (List.zipWith (· && ·) (gridMask p (fieldColumns p rows a))
                                (gridMask p (fieldColumns p rows b))) ≤ a.length-1 := by
  rw [gridOverlapAsEvaluationAgreement p rows a b hp, List.countP_eq_length_filter]
  let good := (List.range rows).filter (fun i => evalHornerMod p i a == evalHornerMod p i b)
  let roots := good.map (fun x : Nat => (x:Int))
  have hgood : good.Nodup := List.nodup_range.filter _
  have rootsNo : roots.Nodup := nodupMapOn good (fun x : Nat => (x:Int)) hgood (by
    intro i hi j hj same
    omega)
  have short (r : Int) (hr : r ∈ roots) : 0 ≤ r ∧ r < (p:Int) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have bd := List.mem_range.mp (List.mem_filter.mp hi).1
    omega
  let cs := trimZeros (signedCoeffDiff a b)
  obtain ⟨lead,hl,origin,nonzero⟩ := trimLeadingCoefficient _ (signedDiffNonzero a b width diff)
  obtain ⟨x,hx,y,hy,eq⟩ := diffMemberOrigin _ _ _ origin
  have leading : ¬ (p:Int) ∣ lead := by
    have xx := ha x hx
    have yy := hb y hy
    rw [eq]
    exact smallSignedDifferenceNotDivisible p x y (by omega) (by omega) (by omega) (by omega) (by omega)
  have hroots (r : Int) (hr : r ∈ roots) : (p:Int) ∣ intPoly r cs := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, hm⟩ := List.mem_filter.mp hi
    have e := beq_iff_eq.mp hm
    simp only [evalHornerModCorrect] at e
    unfold cs
    rw [trimEvaluation, signedCoeffDiffValue a b i width, Int.dvd_iff_emod_eq_zero]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    simpa only [← Int.natCast_emod] using congrArg (fun z : Nat => (z:Int)) e
  have distinct (i j : Int) (hi : i ∈ roots) (hj : j ∈ roots) (hn : i ≠ j) : ¬ (p:Int) ∣ i-j :=
    smallSignedDifferenceNotDivisible p i j (short i hi).1 (short i hi).2
      (short j hj).1 (short j hj).2 hn
  have bound := modularRootCount p cancel cs lead hl leading roots rootsNo distinct hroots
  have csz : cs.length ≤ a.length := by
    have ht := trimLength (signedCoeffDiff a b)
    simp only [signedCoeffDiff, List.length_zipWith, width, Nat.min_self] at ht
    simpa [cs, signedCoeffDiff, width] using ht
  change good.length ≤ a.length - 1
  change (good.map (fun x : Nat => (x:Int))).length ≤ _ at bound
  rw [List.length_map] at bound
  omega

#print axioms distinctPolynomialGridOverlap
end Pilot
