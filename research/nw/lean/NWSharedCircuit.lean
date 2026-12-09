import NWPredictionBit
import WireRelocation
import NWQuadraticParams

namespace Pilot

abbrev LookupSpec := List Nat × (List Bool → Bool)

def emitSharedLookups (base : Nat) : List LookupSpec → List SemGate × List Nat
  | [] => ([], [])
  | (ins, f) :: rest =>
    let g := emitLookup base ins f
    let next := base + g.length
    let r := emitSharedLookups next rest
    (g ++ r.1, (next - 1) :: r.2)

theorem sharedLookupCost (specs : List LookupSpec) (base k : Nat)
    (bounds : ∀ s ∈ specs, s.1.length ≤ k) :
    (emitSharedLookups base specs).1.length ≤ specs.length * (5 * 2^k) := by
  induction specs generalizing base with
  | nil => simp [emitSharedLookups]
  | cons s specs ih =>
    obtain ⟨ins, f⟩ := s
    let gs := emitLookup base ins f
    have h := emitLookupCount base ins f
    have ht := ih (base + gs.length) (fun s hs => bounds s (List.mem_cons_of_mem _ hs))
    have ha : 2 ^ ins.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2)
      (bounds (ins, f) (by simp))
    have hab := Nat.mul_le_mul_left 5 ha
    change gs.length + 4 = _ at h
    change (gs ++ (emitSharedLookups (base + gs.length) specs).1).length ≤ _
    rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sharedLookupFanInTwo (specs : List LookupSpec) (base : Nat) :
    ∀ g ∈ (emitSharedLookups base specs).1, g.2.length ≤ 2 := by
  induction specs generalizing base with
  | nil => simp [emitSharedLookups]
  | cons s specs ih =>
    obtain ⟨ins,f⟩ := s
    intro g hg
    change g ∈ emitLookup base ins f ++ (emitSharedLookups (base + (emitLookup base ins f).length) specs).1 at hg
    rcases List.mem_append.mp hg with l | r
    · exact emitLookupFanInTwo base ins f g l
    · exact ih _ g r

theorem sharedLookupCorrect (specs : List LookupSpec) (w : List Bool)
    (live : ∀ s ∈ specs, ∀ i ∈ s.1, i < w.length) :
    let r := emitSharedLookups w.length specs
    let v := r.1.foldl runGate w
    (∀ i ∈ r.2, i < v.length) ∧
    r.2.map (wire v) = specs.map (fun s => s.2 (s.1.map (wire w))) := by
  induction specs generalizing w with
  | nil => simp [emitSharedLookups]
  | cons s specs ih =>
    obtain ⟨ins,f⟩ := s
    let g := emitLookup w.length ins f
    let buf := g.foldl runGate w
    let next := w.length + g.length
    let r := emitSharedLookups next specs
    let final := r.1.foldl runGate buf
    have lBuf : buf.length = next := gateFoldLength g w
    have lFinal : final.length = next + r.1.length := by
      change (r.1.foldl runGate buf).length = _
      rw [gateFoldLength, lBuf]
    have glen : 0 < g.length := by
      have h := emitLookupCount w.length ins f
      have p : 0 < 2 ^ ins.length := Nat.pow_pos (by decide)
      change g.length + 4 = _ at h
      omega
    have headLive : next - 1 < buf.length := by rw [lBuf]; omega
    have headEval : wire buf (next - 1) = f (ins.map (wire w)) :=
      emitLookupCorrect w ins f (live (ins,f) (by simp))
    have htail := ih buf (fun p hp i hi => by
      have h := live p (List.mem_cons_of_mem _ hp) i hi
      rw [lBuf]
      omega)
    rw [lBuf] at htail
    change (∀ i ∈ r.2, i < final.length) ∧
      r.2.map (wire final) = specs.map (fun s => s.2 (s.1.map (wire buf))) at htail
    have noMove : specs.map (fun s => s.2 (s.1.map (wire buf))) =
        specs.map (fun s => s.2 (s.1.map (wire w))) := by
      apply List.map_congr_left
      intro p hp
      apply congrArg p.2
      apply List.map_congr_left
      intro i hi
      exact wireFoldPrefix g w (live p (List.mem_cons_of_mem _ hp) i hi)
    change (∀ i ∈ (next - 1) :: r.2, i < ( (g ++ r.1).foldl runGate w).length) ∧
      ((next - 1) :: r.2).map (wire ((g ++ r.1).foldl runGate w)) =
        ((ins,f) :: specs).map (fun s => s.2 (s.1.map (wire w)))
    rw [List.foldl_append]
    change (∀ i ∈ (next - 1) :: r.2, i < final.length) ∧ _
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · rw [lFinal]; omega
      · exact htail.1 _ m
    · simp only [List.map_cons]
      rw [wireFoldPrefix r.1 buf headLive, headEval, htail.2, noMove]

#print axioms sharedLookupCorrect
#print axioms sharedLookupCost
#print axioms sharedLookupFanInTwo


def attachInputs (base z : Nat) (inds : List Nat) (gs : List SemGate) (out : Nat) :
    List SemGate × Nat :=
  let loc := extendLayout inds.length base (fun i => inds.getD i z)
  (relocateGates loc z inds.length gs, redirect (inds.length + gs.length) z loc out)

theorem attachInputsCorrect (w : List Bool) (z : Nat) (inds : List Nat)
    (gs : List SemGate) (out : Nat) (hz : z < w.length) (h0 : wire w z = false)
    (hid : ∀ i ∈ inds, i < w.length) :
    let a := attachInputs w.length z inds gs out
    let final := a.1.foldl runGate w
    a.2 < final.length ∧
      wire final a.2 = wire (gs.foldl runGate (inds.map (wire w))) out := by
  let rho := fun i => inds.getD i z
  let old := inds.map (wire w)
  have oldLen : old.length = inds.length := List.length_map _
  have layout : Layout rho old w := by
    intro i hi
    have j : i < inds.length := by simpa [oldLen] using hi
    have get : rho i = inds[i] := by simp [rho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j]
    rw [get]
    refine ⟨hid _ (List.getElem_mem j), ?_⟩
    unfold wire
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, old, wire]
  let a := attachInputs w.length z inds gs out
  have ev := relocatedBlockOutput old w rho z out gs layout hz h0
  have len : a.1.length = gs.length := relocateGatesLength _ _ _ _
  have finalLen : (a.1.foldl runGate w).length = w.length + gs.length := by
    rw [gateFoldLength, len]
  change a.2 < (a.1.foldl runGate w).length ∧ _
  constructor
  · rw [finalLen]
    change redirect (inds.length + gs.length) z (extendLayout inds.length w.length rho) out < _
    unfold redirect
    split
    · rename_i h
      unfold extendLayout
      split
      · rename_i h'
        have hh := (layout out (by rw [oldLen]; exact h')).1
        omega
      · omega
    · omega
  · dsimp only at ev
    rw [gateFoldLength, oldLen] at ev
    exact ev

theorem attachInputsLength (base z : Nat) (inds : List Nat) (gs : List SemGate) (out : Nat) :
    (attachInputs base z inds gs out).1.length = gs.length := relocateGatesLength _ _ _ _

theorem attachInputsFanInTwo (base z : Nat) (inds : List Nat) (gs : List SemGate) (out : Nat)
    (hg : ∀ g ∈ gs, g.2.length ≤ 2) :
    ∀ g ∈ (attachInputs base z inds gs out).1, g.2.length ≤ 2 := by
  intro g h
  have mem : g.2.length ∈ ((attachInputs base z inds gs out).1).map (fun h => h.2.length) :=
    List.mem_map.mpr ⟨g, h, rfl⟩
  change g.2.length ∈ (relocateGates _ _ _ gs).map _ at mem
  rw [relocationKeepsFanIn] at mem
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact hg u hu

def emitPredictorTail (base l r : Nat) (tie flip : Bool) : List SemGate :=
  let x := if flip then r else l
  let y := if flip then l else r
  [(gateNOT, [x]), ((if tie then gateOR else gateAND), [base, y])]

theorem predictorTailLength (base l r : Nat) (tie flip : Bool) :
    (emitPredictorTail base l r tie flip).length = 2 := by
  rfl

theorem predictorTailFanInTwo (base l r : Nat) (tie flip : Bool) :
    ∀ g ∈ emitPredictorTail base l r tie flip, g.2.length ≤ 2 := by
  intro g h
  simp only [emitPredictorTail, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp

theorem predictorTailCorrect (w : List Bool) (l r : Nat) (tie flip : Bool)
    (hl : l < w.length) (hr : r < w.length) :
    wire ((emitPredictorTail w.length l r tie flip).foldl runGate w) (w.length + 1) =
      predictBit tie (if flip then !(wire w l) else wire w l)
        (if flip then !(wire w r) else wire w r) := by
  let x := if flip then r else l
  let y := if flip then l else r
  have hy : y < w.length := by cases flip <;> assumption
  let b := !wire w x
  let buf := w ++ [b]
  have len : buf.length = w.length + 1 := by simp [buf]
  have xval : wire buf w.length = b := wireAtAppendOne w b
  have yval : wire buf y = wire w y := wireBelowAppend w _ hy
  let op := if tie then gateOR else gateAND
  change wire (buf ++ [op [wire buf w.length, wire buf y]]) _ = _
  rw [← len, wireAtAppendOne, xval, yval]
  dsimp only [op, b, x, y]
  cases tie <;> cases flip <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    cases (wire w l) <;> cases (wire w r) <;> decide

#print axioms attachInputsCorrect
#print axioms attachInputsFanInTwo
#print axioms predictorTailCorrect


def composeArms (base z : Nat) (left right : List Nat) (d : List SemGate) (out : Nat)
    (tie flip : Bool) : List SemGate :=
  let v0 := attachInputs base z left d out
  let v1 := attachInputs (base + v0.1.length) z right d out
  v0.1 ++ v1.1 ++ emitPredictorTail (base + v0.1.length + v1.1.length) v0.2 v1.2 tie flip

theorem composeArmsLength (base z : Nat) (left right : List Nat) (d : List SemGate) (out : Nat)
    (tie flip : Bool) : (composeArms base z left right d out tie flip).length = 2 * d.length + 2 := by
  simp only [composeArms, List.length_append, predictorTailLength, attachInputsLength]
  omega

theorem composeArmsFanInTwo (base z : Nat) (left right : List Nat) (d : List SemGate) (out : Nat)
    (tie flip : Bool) (hd : ∀ g ∈ d, g.2.length ≤ 2) :
    ∀ g ∈ composeArms base z left right d out tie flip, g.2.length ≤ 2 := by
  intro g h
  simp only [composeArms, List.mem_append] at h
  rcases h with (l | r) | t
  · exact attachInputsFanInTwo _ _ _ _ _ hd _ l
  · exact attachInputsFanInTwo _ _ _ _ _ hd _ r
  · exact predictorTailFanInTwo _ _ _ _ _ _ t

theorem composeArmsCorrect (w : List Bool) (z : Nat) (left right : List Nat)
    (d : List SemGate) (out : Nat) (tie flip : Bool)
    (zlive : z < w.length) (zfalse : wire w z = false)
    (leftLive : ∀ i ∈ left, i < w.length)
    (rightLive : ∀ i ∈ right, i < w.length) :
    let gs := composeArms w.length z left right d out tie flip
    let d0 := wire (d.foldl runGate (left.map (wire w))) out
    let d1 := wire (d.foldl runGate (right.map (wire w))) out
    wire (gs.foldl runGate w) (w.length + gs.length - 1) =
      predictBit tie (if flip then !d0 else d0) (if flip then !d1 else d1) := by
  let a := attachInputs w.length z left d out
  let va := a.1.foldl runGate w
  let la := w.length + a.1.length
  have hva : va.length = la := gateFoldLength a.1 w
  let b := attachInputs la z right d out
  let vb := b.1.foldl runGate va
  have hvb : vb.length = la + b.1.length := by
    change (b.1.foldl runGate va).length = _
    rw [gateFoldLength, hva]
  have aa := attachInputsCorrect w z left d out zlive zfalse leftLive
  change a.2 < va.length ∧ _ at aa
  have zla : z < va.length := by rw [hva]; omega
  have zfa : wire va z = false := (wireFoldPrefix _ _ zlive).trans zfalse
  have rla : ∀ i ∈ right, i < va.length := by
    intro i hi
    have rr := rightLive i hi
    rw [hva]; omega
  have bb := attachInputsCorrect va z right d out zla zfa rla
  rw [hva] at bb
  change b.2 < vb.length ∧ wire vb b.2 = _ at bb
  have oldR : right.map (wire va) = right.map (wire w) :=
    List.map_congr_left (fun i hi => wireFoldPrefix a.1 w (rightLive i hi))
  rw [oldR] at bb
  have lv : a.2 < vb.length := by rw [hvb, ← hva]; have p := aa.1; omega
  have lval : wire vb a.2 = wire (d.foldl runGate (left.map (wire w))) out :=
    (wireFoldPrefix _ _ aa.1).trans aa.2
  have tail := predictorTailCorrect vb a.2 b.2 tie flip lv bb.1
  rw [lval, bb.2, hvb] at tail
  dsimp only
  unfold composeArms
  rw [List.foldl_append, List.foldl_append, List.length_append, List.length_append, predictorTailLength]
  have idx : w.length + (a.1.length + b.1.length + 2) - 1 = la + b.1.length + 1 := by
    dsimp [la]
    omega
  rw [idx]
  exact tail

theorem assembledBudget (a slots pc base : Nat) (specs : List LookupSpec)
    (z : Nat) (left right : List Nat) (d : List SemGate) (out : Nat) (tie flip : Bool)
    (hslots : specs.length ≤ slots) (hd : d.length ≤ pc)
    (hk : ∀ s ∈ specs, s.1.length ≤ 2 * a) :
    2 + (emitSharedLookups base specs).1.length +
      (composeArms (base + (emitSharedLookups base specs).1.length) z left right d out tie flip).length ≤
        witnessCircuitCap a slots pc := by
  have hl := sharedLookupCost specs base (2*a) hk
  have hs := Nat.mul_le_mul_right (5 * 2^(2*a)) hslots
  rw [composeArmsLength]
  unfold witnessCircuitCap
  rw [Nat.add_mul, Nat.mul_comm (5 * 2 ^ (2 * a)) slots]
  omega

#print axioms composeArmsCorrect
#print axioms composeArmsFanInTwo
#print axioms assembledBudget


def InBinaryBasis (g : SemGate) : Prop :=
  g.1 = gateAND ∨ g.1 = gateOR ∨ g.1 = gateNOT

theorem emitLookupInBasis (base : Nat) (inputs : List Nat) (f : List Bool → Bool) :
    ∀ g ∈ emitLookup base inputs f, InBinaryBasis g := by
  induction inputs generalizing base f with
  | nil =>
    intro g hg
    rw [emitLookup] at hg
    have e := List.mem_singleton.mp hg
    rw [e]
    cases f [] <;> simp [InBinaryBasis]
  | cons i ins ih =>
    intro g hg
    rw [emitLookup, List.mem_append, List.mem_append] at hg
    rcases hg with (l | r) | t
    · exact ih _ _ _ l
    · exact ih _ _ _ r
    · simp [muxBlock] at t
      rcases t with h | h | h | h <;> rw [h] <;> simp [InBinaryBasis]

theorem sharedLookupsInBasis (specs : List LookupSpec) (base : Nat) :
    ∀ g ∈ (emitSharedLookups base specs).1, InBinaryBasis g := by
  induction specs generalizing base with
  | nil => simp [emitSharedLookups]
  | cons s specs ih =>
    obtain ⟨ins,f⟩ := s
    intro g hg
    change g ∈ emitLookup base ins f ++ (emitSharedLookups (base + (emitLookup base ins f).length) specs).1 at hg
    rcases List.mem_append.mp hg with l | r
    · exact emitLookupInBasis base ins f g l
    · exact ih _ g r

theorem relocateInBasis (rho : Nat → Nat) (z live : Nat) (gs : List SemGate)
    (basis : ∀ g ∈ gs, InBinaryBasis g) :
    ∀ g ∈ relocateGates rho z live gs, InBinaryBasis g := by
  induction gs generalizing live with
  | nil => simp [relocateGates]
  | cons s gs ih =>
    intro g h
    rw [relocateGates] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact basis s (by simp)
    · exact ih _ (fun g hg => basis g (List.mem_cons_of_mem _ hg)) g m

theorem composeArmsInBasis (base z : Nat) (left right : List Nat) (d : List SemGate) (out : Nat)
    (tie flip : Bool) (basis : ∀ g ∈ d, InBinaryBasis g) :
    ∀ g ∈ composeArms base z left right d out tie flip, InBinaryBasis g := by
  intro g h
  simp only [composeArms, List.mem_append] at h
  rcases h with (l | r) | t
  · exact relocateInBasis _ _ _ _ basis _ l
  · exact relocateInBasis _ _ _ _ basis _ r
  · simp only [emitPredictorTail, List.mem_cons, List.not_mem_nil, or_false] at t
    rcases t with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · cases tie <;> simp [InBinaryBasis]

#print axioms sharedLookupsInBasis
#print axioms composeArmsInBasis
end Pilot
