import NWTwoArms
namespace Pilot

def nwConcretePivot (e a m p i : Nat) (table fixed : List Bool) (ell : Nat)
    (test : List SemGate) (out : Nat) (tie flip : Bool) : List SemGate :=
  let masks := parameterMask e a m p
  let u := unmarked (masks i)
  let r := emitSharedLookups ell (prefixSpecs masks i (fixed.take u) (fun x => table.getD (addressValue x) false))
  r.1 ++ pivotCircuit (ell+r.1.length) r.2 (fixed.drop u) test out tie flip

theorem concretePivotCorrect (e a m p i k : Nat) (table x fixed : List Bool)
    (test : List SemGate) (out : Nat) (tie flip : Bool)
    (prime : ∃ P, primeBase e a m < P ∧ P ≤ 2*primeBase e a m ∧ PrimeByDivisors P)
    (hChosen : boundedPrime (primeBase e a m) = some p)
    (hi : i < outputSlots a m)
    (hx : x.length = e*(m+1))
    (hf : fixed.length = unmarked (parameterMask e a m p i ++ List.replicate k false))
    (hd : ∀ g ∈ test, InBinaryBasis g) :
    let D := seedMultiplier e a * (m*m+1)
    let seed := joinMasked (parameterMask e a m p i ++ List.replicate k false) x fixed
    let pred := nwConcretePivot e a m p i table fixed (e*(m+1)) test out tie flip
    let f := fun b => wire (test.foldl runGate (pivotWord i (nwExecutable e a table (seed.take D)) b (seed.drop D))) out
    pred.length ≤ i*(5*2^(2*a))+2*test.length+4 ∧
    (∀ g ∈ pred, InBinaryBasis g) ∧
    wire (pred.foldl runGate x) (x.length+pred.length-1) =
      predictBit tie (if flip then !(f false) else f false) (if flip then !(f true) else f true) := by
  obtain ⟨p',hp',shape,overlap⟩ := finiteC3DesignGivenPrimeWindow e a m prime
  have eq : p' = p := Option.some.inj (hp'.symm.trans hChosen)
  subst p'
  let masks := parameterMask e a m p
  let y := fixed.take (unmarked (masks i))
  let tail := fixed.drop (unmarked (masks i))
  let s := joinMasked (masks i) x y
  let truth := fun z : List Bool => table.getD (addressValue z) false
  let specs := prefixSpecs masks i y truth
  have hxm : x.length = marked (masks i) := hx.trans (shape i).2.symm
  have hym : y.length = unmarked (masks i) := by
    have hu : unmarked (masks i) ≤ fixed.length := by
      rw [hf]
      simp only [masks, unmarked, List.countP_append]
      omega
    simp [y, Nat.min_eq_left hu]
  have hs : s.length = seedMultiplier e a * (m*m+1) :=
    (splitJoinMasked (masks i) x y hxm hym).2.trans (shape i).1
  have hseed := joinWithFixedNoise (masks i) x fixed k hxm hf
  change _ = s ++ tail at hseed
  have spec (j : Nat) (hj : j < i) :=
    overlapSpecReads (masks i) (masks j) x y truth ((shape j).1.trans (shape i).1.symm) hxm hym
  have hLive : ∀ b ∈ specs, ∀ h ∈ b.1, h < x.length := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact (spec j (List.mem_range.mp hj)).2.2
  have hArity : ∀ b ∈ specs, b.1.length ≤ 2*a := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hj' := List.mem_range.mp hj
    rw [(spec j hj').2.1]
    exact overlap i j hi (Nat.lt_trans hj' hi) (Nat.ne_of_gt hj')
  have hc := realizedSharedArms specs x tail (2*a) test out tie flip hLive hArity hd
  have hRead : specs.map (fun b => b.2 (b.1.map (wire x))) = (nwExecutable e a table s).take i := by
    rw [executableOfExactLengths e a m p table s hs hChosen]
    simp only [specs, prefixSpecs, emitWord, ← List.map_take, List.take_range,
      Nat.min_eq_left (Nat.le_of_lt hi), List.map_map]
    apply List.map_congr_left
    intro j hj
    exact (spec j (List.mem_range.mp hj)).1.trans (lookupByFilterCorrect false _ _).symm
  dsimp only at hc ⊢
  change joinMasked (masks i ++ List.replicate k false) x fixed = _ at hseed
  rw [hseed, ← hs, List.take_left, List.drop_left]
  simp only [pivotWord, ← hRead]
  change ((emitSharedLookups (e*(m+1)) specs).1 ++ _).length ≤ _ ∧ _ ∧ _
  rw [← hx]
  simpa only [nwConcretePivot, specs, prefixSpecs, List.length_map, List.length_range] using hc

#print axioms concretePivotCorrect

theorem concretePivotFanInTwo (e a m p i : Nat) (table fixed : List Bool) (ell : Nat)
    (test : List SemGate) (out : Nat) (tie flip : Bool)
    (hd : ∀ g ∈ test, g.2.length ≤ 2) :
    ∀ g ∈ nwConcretePivot e a m p i table fixed ell test out tie flip, g.2.length ≤ 2 := by
  intro g hg
  rw [nwConcretePivot, List.mem_append] at hg
  rcases hg with h | h
  · exact sharedLookupFanInTwo _ _ _ h
  · rw [pivotCircuit, List.mem_append] at h
    rcases h with ha | ha
    · simp [pivotConstants] at ha
      rcases ha with rfl | rfl <;> decide
    · exact composeArmsFanInTwo _ _ _ _ _ _ _ _ hd _ ha

#print axioms concretePivotFanInTwo

theorem executableGapGivesSmallCircuit (e a m : Nat) (table : List Bool)
    (test : List SemGate) (out : Nat) (q : Int)
    (hq : 8 * Int.ofNat (outputSlots a m) ≤ q)
    (hd : ∀ g ∈ test, InBinaryBasis g ∧ g.2.length ≤ 2)
    (prime : ∃ P, primeBase e a m < P ∧ P ≤ 2*primeBase e a m ∧ PrimeByDivisors P)
    (gap :
      let d := seedMultiplier e a * (m*m+1)
      let n := outputSlots a m
      let f := fun j => hybridCount n j (allSeeds d) (nwExecutable e a table)
        (fun r => wire (test.foldl runGate r) out)
      let M := (2:Int)^d * (2:Int)^n
      M < 8 * (f n - f 0) ∨ M < 8 * (f 0 - f n)) :
    let ell := e*(m+1)
    ∃ c : List SemGate,
      c.length ≤ (outputSlots a m)*(5*2^(2*a))+2*test.length+4 ∧
      (∀ g ∈ c, InBinaryBasis g ∧ g.2.length ≤ 2) ∧
      (q+2) * Int.ofNat (2^ell) <
        q * (2 * Int.ofNat ((allSeeds ell).countP (fun x =>
          wire (c.foldl runGate x) (ell+c.length-1) == table.getD (addressValue x) false))) := by
  obtain ⟨p,hp,i,k,hik,fixed,hf,flip,tie,hh⟩ :=
    executableHybridPredictor e a m table (fun r => wire (test.foldl runGate r) out) q hq prime gap
  have hi : i < outputSlots a m := by omega
  let c := nwConcretePivot e a m p i table fixed (e*(m+1)) test out tie flip
  have cert (x : List Bool) (hx : x.length = e*(m+1)) :=
    concretePivotCorrect e a m p i k table x fixed test out tie flip prime hp hi hx
      ((memAllSeeds _ _).mp hf) (fun g hg => (hd g hg).1)
  have h0 := cert (List.replicate (e*(m+1)) false) (by simp)
  have size : c.length ≤ (outputSlots a m)*(5*2^(2*a))+2*test.length+4 := by
    have h := Nat.mul_le_mul_right (5*2^(2*a)) (Nat.le_of_lt hi)
    have h' := h0.1
    change c.length ≤ _ at h'
    omega
  refine ⟨c,size,?_,?_⟩
  · intro g hg
    exact ⟨h0.2.1 g hg, concretePivotFanInTwo e a m p i table fixed _ test out tie flip
      (fun v hv => (hd v hv).2) g hg⟩
  have hc : (allSeeds (e*(m+1))).countP (fun x =>
      wire (c.foldl runGate x) (e*(m+1)+c.length-1) == table.getD (addressValue x) false) =
    (allSeeds (e*(m+1))).countP (fun x =>
      let D := seedMultiplier e a * (m*m+1)
      let u := joinMasked (parameterMask e a m p i ++ List.replicate k false) x fixed
      let f := fun b => wire (test.foldl runGate (pivotWord i (nwExecutable e a table (u.take D)) b (u.drop D))) out
      predictBit tie (if flip then !(f false) else f false) (if flip then !(f true) else f true)
        == table.getD (addressValue x) false) := by
    apply List.countP_congr
    intro x hx
    have hxl := (memAllSeeds _ _).mp hx
    have h := (cert x hxl).2.2
    rw [hxl] at h
    change ((wire (c.foldl runGate x) (e*(m+1)+c.length-1) == _) = true) ↔ _
    rw [h]
  rw [hc]
  exact hh

#print axioms executableGapGivesSmallCircuit
end Pilot
