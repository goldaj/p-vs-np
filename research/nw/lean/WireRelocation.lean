/- Relocation interface for the hub's missing-wire-is-false semantics.
   Self-authored model; no OpenGoat pack evaluated. -/
namespace Pilot

def wire (w : List Bool) (i : Nat) : Bool := w.getD i false

def redirect (live falseWire : Nat) (rho : Nat → Nat) (i : Nat) : Nat :=
  if i < live then rho i else falseWire

def Layout (rho : Nat → Nat) (old big : List Bool) : Prop :=
  ∀ i < old.length, rho i < big.length ∧ wire big (rho i) = wire old i

theorem wireBelowAppend (old tail : List Bool) {i : Nat}
    (hi : i < old.length) :
    wire (old ++ tail) i = wire old i := by
  simp only [wire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wireAtAppendOne (old : List Bool) (b : Bool) :
    wire (old ++ [b]) old.length = b := by
  simp [wire, List.getD_eq_getElem?_getD]

theorem readAtRedirect (rho : Nat → Nat) (old big : List Bool)
    (falseWire : Nat) (layout : Layout rho old big)
    (false_value : wire big falseWire = false) (i : Nat) :
    wire big (redirect old.length falseWire rho i) = wire old i := by
  by_cases h : i < old.length
  · simpa [redirect, h] using (layout i h).2
  · rw [redirect, ite_eq_right h, false_value]
    simp [wire, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem evalRelocatedGate (rho : Nat → Nat) (old big : List Bool)
    (falseWire : Nat) (layout : Layout rho old big)
    (false_value : wire big falseWire = false) (op : List Bool → Bool)
    (inputs : List Nat) :
    op ((inputs.map (redirect old.length falseWire rho)).map (wire big)) =
      op (inputs.map (wire old)) := by
  rw [List.map_map]
  apply congrArg op
  exact List.map_congr_left (fun i _ => readAtRedirect rho old big falseWire layout false_value i)

theorem layoutAfterAppend (rho : Nat → Nat) (old big : List Bool)
    (layout : Layout rho old big) (fresh : rho old.length = big.length) (b : Bool) :
    Layout rho (old ++ [b]) (big ++ [b]) := by
  intro i hi
  have hlen : i < old.length + 1 := by simpa using hi
  by_cases hprev : i < old.length
  · have hbig := (layout i hprev).1
    refine ⟨by simp; omega, ?_⟩
    rw [wireBelowAppend big [b] hbig, wireBelowAppend old [b] hprev]
    exact (layout i hprev).2
  · have h : i = old.length := by omega
    subst i
    rw [fresh, wireAtAppendOne, wireAtAppendOne]
    exact ⟨by simp, rfl⟩

theorem preserveThroughGate (rho : Nat → Nat) (old big : List Bool)
    (falseWire : Nat) (layout : Layout rho old big)
    (false_value : wire big falseWire = false) (fresh : rho old.length = big.length)
    (op : List Bool → Bool) (inputs : List Nat) :
    Layout rho
      (old ++ [op (inputs.map (wire old))])
      (big ++ [op ((inputs.map (redirect old.length falseWire rho)).map (wire big))]) := by
  rw [evalRelocatedGate rho old big falseWire layout false_value op inputs]
  exact layoutAfterAppend rho old big layout fresh _

theorem missingWireCanBecomeLive :
    wire [true] 1 = false ∧ wire ([true] ++ [true]) 1 = true := by decide

#print axioms readAtRedirect
#print axioms preserveThroughGate
#print axioms missingWireCanBecomeLive

abbrev SemGate := (List Bool → Bool) × List Nat

def runGate (w : List Bool) (g : SemGate) : List Bool :=
  w ++ [g.1 (g.2.map (wire w))]

def relocateGates (rho : Nat → Nat) (zeroWire : Nat) :
    Nat → List SemGate → List SemGate
  | _, [] => []
  | live, g :: gs =>
    (g.1, g.2.map (redirect live zeroWire rho)) ::
      relocateGates rho zeroWire (live + 1) gs

theorem relocationKeepsFanIn (rho : Nat → Nat) (zeroWire live : Nat)
    (gs : List SemGate) :
    (relocateGates rho zeroWire live gs).map (fun g => g.2.length) =
      gs.map (fun g => g.2.length) := by
  induction gs generalizing live with
  | nil => rfl
  | cons g gs ih => simp [relocateGates, ih]

theorem relocateFold (rho : Nat → Nat) (zeroWire : Nat)
    (gs : List SemGate) (old big : List Bool)
    (hLayout : Layout rho old big)
    (hZeroLive : zeroWire < big.length)
    (hZero : wire big zeroWire = false)
    (hFresh : ∀ j, rho (old.length + j) = big.length + j) :
    Layout rho
      (gs.foldl runGate old)
      ((relocateGates rho zeroWire old.length gs).foldl runGate big) := by
  induction gs generalizing old big with
  | nil => exact hLayout
  | cons g gs ih =>
    let og := runGate old g
    let bg := runGate big (g.1, g.2.map (redirect old.length zeroWire rho))
    have same := preserveThroughGate rho old big zeroWire hLayout hZero
      (by simpa using hFresh 0) g.1 g.2
    have oldEq : og.length = old.length + 1 := by simp [og, runGate]
    have bigEq : bg.length = big.length + 1 := by simp [bg, runGate]
    have still : wire bg zeroWire = false := by
      unfold bg runGate
      rw [wireBelowAppend big _ hZeroLive, hZero]
    have fresh' : ∀ j, rho (og.length + j) = bg.length + j := by
      intro j
      rw [oldEq, bigEq, Nat.add_assoc, Nat.add_assoc]
      exact hFresh (1+j)
    change Layout rho (gs.foldl runGate og)
      ((relocateGates rho zeroWire (old.length + 1) gs).foldl runGate bg)
    rw [← oldEq]
    exact ih og bg same (by rw [bigEq]; omega) still fresh'

#print axioms relocateFold
#print axioms relocationKeepsFanIn

def extendLayout (oldLen bigLen : Nat) (rho : Nat → Nat) (i : Nat) : Nat :=
  if i < oldLen then rho i else bigLen + (i - oldLen)

theorem gateFoldLength (gs : List SemGate) (w : List Bool) :
    (gs.foldl runGate w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [runGate, ih]; omega

theorem relocateGatesLength (rho : Nat → Nat) (zeroWire live : Nat)
    (gs : List SemGate) :
    (relocateGates rho zeroWire live gs).length = gs.length := by
  induction gs generalizing live with
  | nil => rfl
  | cons g gs ih => simp [relocateGates, ih]

theorem relocatedBlockOutput (old big : List Bool) (inputMap : Nat → Nat)
    (zeroWire out : Nat) (gs : List SemGate) (hMap : Layout inputMap old big)
    (hZeroLive : zeroWire < big.length) (hZero : wire big zeroWire = false) :
    let rho := extendLayout old.length big.length inputMap
    let finalOld := gs.foldl runGate old
    let finalBig := (relocateGates rho zeroWire old.length gs).foldl runGate big
    wire finalBig (redirect finalOld.length zeroWire rho out) = wire finalOld out := by
  dsimp only
  let rho := extendLayout old.length big.length inputMap
  let actualGates := relocateGates rho zeroWire old.length gs
  have started : Layout rho old big := by
    intro i hi
    simpa [rho, extendLayout, hi] using hMap i hi
  have fresh (j : Nat) : rho (old.length + j) = big.length + j := by
    have nlt : ¬ old.length + j < old.length := by omega
    simp [rho, extendLayout, nlt]
  have final := relocateFold rho zeroWire gs old big started hZeroLive hZero fresh
  have zeroAfter (ys : List SemGate) (buf : List Bool)
      (live : zeroWire < buf.length) (hz : wire buf zeroWire = false) :
      wire (ys.foldl runGate buf) zeroWire = false := by
    induction ys generalizing buf with
    | nil => exact hz
    | cons h hs ih =>
      change wire (hs.foldl runGate (runGate buf h)) zeroWire = false
      apply ih
      · simp [runGate]; omega
      · unfold runGate
        rw [wireBelowAppend buf _ live, hz]
  exact readAtRedirect rho (gs.foldl runGate old)
    (actualGates.foldl runGate big) zeroWire final (zeroAfter actualGates big hZeroLive hZero) out

#print axioms gateFoldLength
#print axioms relocateGatesLength
#print axioms relocatedBlockOutput

def gateNOT : List Bool → Bool := fun l => !(l.headD false)
def gateAND : List Bool → Bool := fun l => l.all id
def gateOR : List Bool → Bool := fun l => l.any id

def muxBlock (base s left right : Nat) : List SemGate :=
  [(gateNOT, [s]), (gateAND, [base, left]),
    (gateAND, [s, right]), (gateOR, [base + 1, base + 2])]

theorem muxBlockHasFanInTwo (base s left right : Nat) :
    (muxBlock base s left right).length = 4 ∧
    ∀ g ∈ muxBlock base s left right, g.2.length ≤ 2 := by
  refine ⟨rfl, ?_⟩
  intro g h
  simp only [muxBlock, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> subst g <;> simp

theorem muxBlockCorrect (w : List Bool) (s left right : Nat)
    (hs : s < w.length) (hl : left < w.length) (hr : right < w.length) :
    wire ((muxBlock w.length s left right).foldl runGate w) (w.length + 3) =
       if wire w s then wire w right else wire w left := by
  let ws := wire w s
  let wl := wire w left
  let wr := wire w right
  let nw := w ++ [!ws]
  let lw := nw ++ [(!ws) && wl]
  let rwires := lw ++ [ws && wr]
  have h0 : runGate w (gateNOT, [s]) = nw := rfl
  have hn : wire nw w.length = !ws := wireAtAppendOne w _
  have hnL : wire nw left = wl := wireBelowAppend w _ hl
  have hnS : wire nw s = ws := wireBelowAppend w _ hs
  have hnR : wire nw right = wr := wireBelowAppend w _ hr
  have h1 : runGate nw (gateAND, [w.length, left]) = lw := by
    simp [runGate, gateAND, hn, hnL, lw]
  have hlS : wire lw s = ws := by
    unfold lw
    rw [wireBelowAppend nw _ (by simp [nw]; omega), hnS]
  have hlR : wire lw right = wr := by
    unfold lw
    rw [wireBelowAppend nw _ (by simp [nw]; omega), hnR]
  have h2 : runGate lw (gateAND, [s, right]) = rwires := by
    simp [runGate, gateAND, hlS, hlR, rwires]
  have hnlen : nw.length = w.length + 1 := by simp [nw]
  have hllen : lw.length = w.length + 2 := by simp [lw, hnlen, Nat.add_assoc]
  have hrlen : rwires.length = w.length + 3 := by simp [rwires, hllen, Nat.add_assoc]
  have hr1 : wire rwires (w.length + 1) = ((!ws) && wl) := by
    unfold rwires
    rw [wireBelowAppend lw _ (by omega), ← hnlen]
    exact wireAtAppendOne nw _
  have hr2 : wire rwires (w.length + 2) = (ws && wr) := by
    rw [← hllen]
    exact wireAtAppendOne lw _
  have h3 : runGate rwires (gateOR, [w.length + 1, w.length + 2]) =
      rwires ++ [((!ws) && wl) || (ws && wr)] := by
    simp [runGate, gateOR, hr1, hr2]
  change wire (runGate (runGate (runGate (runGate w (gateNOT, [s]))
    (gateAND, [w.length, left])) (gateAND, [s, right]))
    (gateOR, [w.length + 1, w.length + 2])) (w.length + 3) = _
  rw [h0, h1, h2, h3, ← hrlen, wireAtAppendOne]
  change (((!ws) && wl) || (ws && wr)) = if ws then wr else wl
  cases ws <;> cases wl <;> cases wr <;> decide

#print axioms muxBlockHasFanInTwo
#print axioms muxBlockCorrect

def emitLookup (base : Nat) (inputs : List Nat) (f : List Bool → Bool) : List SemGate :=
  match inputs with
  | [] => [(if f [] then gateAND else gateOR, [])]
  | s :: xs =>
    let l := emitLookup base xs (fun x => f (false :: x))
    let r := emitLookup (base + l.length) xs (fun x => f (true :: x))
    let endBase := base + l.length + r.length
    l ++ r ++ muxBlock endBase s (base + l.length - 1) (endBase - 1)
termination_by inputs.length

theorem emitLookupCount (base : Nat) (inputs : List Nat) (f : List Bool → Bool) :
    (emitLookup base inputs f).length + 4 = 5 * 2 ^ inputs.length := by
  induction inputs generalizing base f with
  | nil => simp [emitLookup]
  | cons s xs ih =>
    let f0 := fun x => f (false :: x)
    let f1 := fun x => f (true :: x)
    let l := emitLookup base xs f0
    let r := emitLookup (base + l.length) xs f1
    have hl := ih base f0
    have hr := ih (base + l.length) f1
    change l.length + 4 = 5 * 2 ^ xs.length at hl
    change r.length + 4 = 5 * 2 ^ xs.length at hr
    rw [emitLookup]
    change (l ++ r ++ muxBlock _ _ _ _).length + 4 = 5 * 2 ^ (xs.length + 1)
    rw [List.length_append, List.length_append, (muxBlockHasFanInTwo _ _ _ _).1,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    omega

theorem emitLookupFanInTwo (base : Nat) (inputs : List Nat) (f : List Bool → Bool) :
    ∀ g ∈ emitLookup base inputs f, g.2.length ≤ 2 := by
  induction inputs generalizing base f with
  | nil =>
    intro g hg
    have eq : g = ((if f [] then gateAND else gateOR), []) := by simpa [emitLookup] using hg
    subst g
    simp
  | cons s xs ih =>
    intro g hg
    rw [emitLookup] at hg
    rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ih base _ g h
      · exact ih _ _ g h
    · exact (muxBlockHasFanInTwo _ _ _ _).2 g h

#print axioms emitLookupCount
#print axioms emitLookupFanInTwo

theorem wireFoldPrefix (gs : List SemGate) (buf : List Bool) {i : Nat}
    (hi : i < buf.length) : wire (gs.foldl runGate buf) i = wire buf i := by
  induction gs generalizing buf with
  | nil => rfl
  | cons g rest ih =>
    change wire (rest.foldl runGate (runGate buf g)) i = wire buf i
    rw [ih (runGate buf g) (by simp [runGate]; omega)]
    exact wireBelowAppend buf _ hi

theorem emitLookupCorrect (w : List Bool) (inputs : List Nat) (f : List Bool → Bool)
    (live : ∀ i ∈ inputs, i < w.length) :
    let gs := emitLookup w.length inputs f
    wire (gs.foldl runGate w) (w.length + gs.length - 1) = f (inputs.map (wire w)) := by
  induction inputs generalizing w f with
  | nil =>
    rw [emitLookup]
    change wire (runGate w (if f [] then gateAND else gateOR, []))
      (w.length + 1 - 1) = f []
    have hv : runGate w (if f [] then gateAND else gateOR, []) = w ++ [f []] := by
      cases h : f [] <;> simp [runGate, gateAND, gateOR]
    rw [hv, Nat.add_sub_cancel, wireAtAppendOne]
  | cons s xs ih =>
    let f0 := fun x => f (false :: x)
    let f1 := fun x => f (true :: x)
    let l := emitLookup w.length xs f0
    let wl := l.foldl runGate w
    let r := emitLookup (w.length + l.length) xs f1
    let wr := r.foldl runGate wl
    have ll : wl.length = w.length + l.length := gateFoldLength l w
    have rr : wr.length = w.length + l.length + r.length := by
      change (r.foldl runGate wl).length = _
      rw [gateFoldLength, ll]
    have hxs : ∀ i ∈ xs, i < w.length := fun i hi => live i (List.mem_cons_of_mem _ hi)
    have hs : s < w.length := live s (by simp)
    have hxs' : ∀ i ∈ xs, i < wl.length := by
      intro i hi
      have h := hxs i hi
      rw [ll]; omega
    have pl : 0 < l.length := by
      have h := emitLookupCount w.length xs f0
      have hp : 0 < 2 ^ xs.length := Nat.pow_pos (by decide)
      change l.length + 4 = _ at h
      omega
    have pr : 0 < r.length := by
      have h := emitLookupCount (w.length + l.length) xs f1
      have hp : 0 < 2 ^ xs.length := Nat.pow_pos (by decide)
      change r.length + 4 = _ at h
      omega
    have leftValue : wire wl (w.length + l.length - 1) = f0 (xs.map (wire w)) :=
      ih w f0 hxs
    have rightValue : wire wr (w.length + l.length + r.length - 1) = f1 (xs.map (wire w)) := by
      have h := ih wl f1 hxs'
      dsimp only at h
      rw [ll] at h
      have hsmap : xs.map (wire wl) = xs.map (wire w) :=
        List.map_congr_left (fun i hi => wireFoldPrefix l w (hxs i hi))
      simpa only [r, wr, hsmap] using h
    have leftLive : w.length + l.length - 1 < wl.length := by rw [ll]; omega
    have leftWr : wire wr (w.length + l.length - 1) = f0 (xs.map (wire w)) :=
      (wireFoldPrefix r wl leftLive).trans leftValue
    have selWr : wire wr s = wire w s :=
      (wireFoldPrefix r wl (by rw [ll]; omega)).trans (wireFoldPrefix l w hs)
    have mux := muxBlockCorrect wr s (w.length + l.length - 1)
      (w.length + l.length + r.length - 1) (by rw [rr]; omega)
      (by rw [rr]; omega) (by rw [rr]; omega)
    rw [selWr, leftWr, rightValue] at mux
    rw [emitLookup]
    change wire ((l ++ r ++ muxBlock _ _ _ _).foldl runGate w)
      (w.length + (l ++ r ++ muxBlock _ _ _ _).length - 1) = _
    rw [List.foldl_append, List.foldl_append, List.length_append, List.length_append,
      (muxBlockHasFanInTwo _ _ _ _).1]
    have hIdx : w.length + (l.length + r.length + 4) - 1 = wr.length + 3 := by
      rw [rr]; omega
    rw [hIdx, ← rr]
    rw [← rr] at mux
    have result :
        (if wire w s then f1 (xs.map (wire w)) else f0 (xs.map (wire w))) =
           f (wire w s :: xs.map (wire w)) := by
      cases wire w s <;> rfl
    rw [result] at mux
    exact mux

#print axioms wireFoldPrefix
#print axioms emitLookupCorrect
end Pilot
