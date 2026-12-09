import NWSharedCircuit
import NWPivotWiring
namespace Pilot

def pivotConstants : List SemGate :=
  [(gateOR, []), (gateAND, [])]

def pivotInputs (rs : List Nat) (base : Nat) (coin : Bool) (tail : List Bool) :
    List Nat :=
  rs ++ (if coin then base+1 else base) ::
    tail.map (fun b => if b then base+1 else base)

theorem pivotConstantsRun (w : List Bool) :
    pivotConstants.foldl runGate w = w ++ [false,true] := by
  simp [pivotConstants, gateOR, gateAND, runGate, List.append_assoc]

theorem pivotInputsLive (rs : List Nat) (base : Nat) (coin : Bool) (tail : List Bool)
    (hr : ∀ i ∈ rs, i < base) :
    ∀ i ∈ pivotInputs rs base coin tail, i < base+2 := by
  intro i hi
  simp only [pivotInputs, List.mem_append, List.mem_cons, List.mem_map] at hi
  rcases hi with h | rfl | ⟨b,_,rfl⟩
  · have := hr i h; omega
  · cases coin <;> simp
  · cases b <;> simp

theorem pivotInputsRead (w : List Bool) (rs : List Nat) (coin : Bool) (tail : List Bool)
    (hr : ∀ i ∈ rs, i < w.length) :
    (pivotInputs rs w.length coin tail).map (wire (pivotConstants.foldl runGate w)) =
      rs.map (wire w) ++ coin :: tail := by
  rw [pivotConstantsRun]
  have low : (rs.map (wire (w ++ [false,true]))) = rs.map (wire w) :=
    List.map_congr_left (fun i hi => wireBelowAppend w _ (hr i hi))
  have read (b : Bool) : wire (w ++ [false,true]) (if b then w.length+1 else w.length) = b := by
    cases b <;> simp [wire, List.getD_eq_getElem?_getD]
  simp only [pivotInputs, List.map_append, List.map_cons, List.map_map, low, read]
  have h : List.map (wire (w ++ [false,true]) ∘ fun b => if b then w.length+1 else w.length) tail = tail := by
    induction tail with
    | nil => rfl
    | cons b t ih => simp only [List.map_cons, Function.comp_apply, read, ih]
  rw [h]

def pivotCircuit (base : Nat) (rs : List Nat) (tail : List Bool)
    (d : List SemGate) (out : Nat) (tie flip : Bool) : List SemGate :=
  pivotConstants ++ composeArms (base+2) base
    (pivotInputs rs base false tail) (pivotInputs rs base true tail) d out tie flip

theorem pivotCircuitSize (base : Nat) (rs : List Nat) (tail : List Bool)
    (d : List SemGate) (out : Nat) (tie flip : Bool) :
    (pivotCircuit base rs tail d out tie flip).length = 2*d.length + 4 := by
  simp [pivotCircuit, pivotConstants, composeArmsLength]

theorem pivotCircuitCorrect (w : List Bool) (rs : List Nat) (tail : List Bool)
    (d : List SemGate) (out : Nat) (tie flip : Bool)
    (hr : ∀ i ∈ rs, i < w.length) :
    let gs := pivotCircuit w.length rs tail d out tie flip
    let pref := rs.map (wire w)
    let r0 := wire (d.foldl runGate (pref ++ false :: tail)) out
    let r1 := wire (d.foldl runGate (pref ++ true :: tail)) out
    wire (gs.foldl runGate w) (w.length + gs.length - 1) =
      predictBit tie (if flip then !r0 else r0) (if flip then !r1 else r1) := by
  let v := pivotConstants.foldl runGate w
  have hv : v.length = w.length+2 := by simp [v, pivotConstantsRun]
  have hz : wire v w.length = false := by simp [v, pivotConstantsRun, wire, List.getD_eq_getElem?_getD]
  have a := composeArmsCorrect v w.length (pivotInputs rs w.length false tail)
    (pivotInputs rs w.length true tail) d out tie flip (by omega) hz
    (by rw [hv]; exact pivotInputsLive _ _ _ _ hr)
    (by rw [hv]; exact pivotInputsLive _ _ _ _ hr)
  change wire _ _ = _
  unfold pivotCircuit
  rw [List.foldl_append, List.length_append]
  change wire _ (w.length + (2 + _) - 1) = _
  rw [← Nat.add_assoc, ← hv]
  simpa only [hv, v, pivotInputsRead _ _ _ _ hr] using a

theorem pivotCircuitBasis (base : Nat) (rs : List Nat) (tail : List Bool)
    (d : List SemGate) (out : Nat) (tie flip : Bool) (basis : ∀ g ∈ d, InBinaryBasis g) :
    ∀ g ∈ pivotCircuit base rs tail d out tie flip, InBinaryBasis g := by
  intro g h
  rcases List.mem_append.mp h with left | right
  · simp [pivotConstants] at left
    rcases left with rfl | rfl <;> simp [InBinaryBasis]
  · exact composeArmsInBasis _ _ _ _ _ _ _ _ basis _ right

#print axioms pivotInputsRead
#print axioms pivotCircuitCorrect
#print axioms pivotCircuitBasis
#print axioms pivotCircuitSize

theorem realizedSharedArms (specs : List LookupSpec) (x tail : List Bool) (k : Nat)
    (d : List SemGate) (out : Nat) (tie flip : Bool)
    (hlive : ∀ s ∈ specs, ∀ b ∈ s.1, b < x.length)
    (harity : ∀ s ∈ specs, s.1.length ≤ k)
    (hd : ∀ g ∈ d, InBinaryBasis g) :
    let r := emitSharedLookups x.length specs
    let gs := r.1 ++ pivotCircuit (x.length+r.1.length) r.2 tail d out tie flip
    let pref := specs.map (fun s => s.2 (s.1.map (wire x)))
    let f := fun b => wire (d.foldl runGate (pref ++ b :: tail)) out
    gs.length ≤ specs.length*(5*2^k)+2*d.length+4 ∧
    (∀ g ∈ gs, InBinaryBasis g) ∧
    wire (gs.foldl runGate x) (x.length+gs.length-1) =
      predictBit tie (if flip then !(f false) else f false) (if flip then !(f true) else f true) := by
  let r := emitSharedLookups x.length specs
  let w := r.1.foldl runGate x
  have hw : w.length = x.length + r.1.length := gateFoldLength _ _
  have hs := sharedLookupCorrect specs x hlive
  change (∀ i ∈ r.2, i < w.length) ∧ _ at hs
  have hc := pivotCircuitCorrect w r.2 tail d out tie flip hs.1
  rw [hs.2, hw] at hc
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, pivotCircuitSize]
    have h := sharedLookupCost specs x.length k harity
    change r.1.length ≤ _ at h
    change r.1.length + (2*d.length + 4) ≤ _
    omega
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact sharedLookupsInBasis specs x.length g h
    · exact pivotCircuitBasis _ _ _ _ _ _ _ hd g h
  · rw [List.foldl_append, List.length_append, ← Nat.add_assoc]
    exact hc

#print axioms realizedSharedArms
end Pilot
