import NWNumericFooling

namespace Pilot

/-- Abstract the published list-of-wires interface without importing a judge pack. -/
structure TaggedBasis (Op : Type) where
  a : Op
  o : Op
  n : Op
  eval : Op → List Bool → Bool
  andCorrect : eval a = gateAND
  orCorrect : eval o = gateOR
  notCorrect : eval n = gateNOT

def AllowedOp (b : TaggedBasis Op) (p : Op) : Prop :=
  p = b.a ∨ p = b.o ∨ p = b.n

def liftGate (b : TaggedBasis Op) (g : Op × List Nat) : SemGate :=
  (b.eval g.1, g.2)

def runTagged (b : TaggedBasis Op) (w : List Bool) (g : Op × List Nat) :
    List Bool := w ++ [b.eval g.1 (g.2.map (fun i => w.getD i false))]

theorem liftGateBasis (b : TaggedBasis Op) (g : Op × List Nat)
    (h : AllowedOp b g.1) : InBinaryBasis (liftGate b g) := by
  rcases h with q | q | q
  · exact Or.inl ((congrArg b.eval q).trans b.andCorrect)
  · exact Or.inr (Or.inl ((congrArg b.eval q).trans b.orCorrect))
  · exact Or.inr (Or.inr ((congrArg b.eval q).trans b.notCorrect))

theorem liftGatesRead (b : TaggedBasis Op) (gs : List (Op × List Nat)) (w : List Bool) :
    (gs.map (liftGate b)).foldl runGate w = gs.foldl (runTagged b) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem lowerBasisGates (b : TaggedBasis Op) (gs : List SemGate)
    (h : ∀ g ∈ gs, InBinaryBasis g) :
    ∃ qs : List (Op × List Nat),
      qs.map (liftGate b) = gs ∧ (∀ g ∈ qs, AllowedOp b g.1) := by
  induction gs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons g gs ih =>
    obtain ⟨qs, hqs, hallowed⟩ := ih (fun q hq => h q (by simp [hq]))
    have hg := h g (by simp)
    obtain ⟨o, ho, he⟩ : ∃ o, AllowedOp b o ∧ b.eval o = g.1 := by
      rcases hg with p | p | p
      · exact ⟨b.a, Or.inl rfl, b.andCorrect.trans p.symm⟩
      · exact ⟨b.o, Or.inr (Or.inl rfl), b.orCorrect.trans p.symm⟩
      · exact ⟨b.n, Or.inr (Or.inr rfl), b.notCorrect.trans p.symm⟩
    refine ⟨(o,g.2)::qs, ?_, ?_⟩
    · simp [liftGate, he, hqs]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hh
      · exact ho
      · exact hallowed q hh

theorem exactTaggedBridge (b : TaggedBasis Op) (gs : List SemGate)
    (h : ∀ g ∈ gs, InBinaryBasis g) :
    ∃ qs : List (Op × List Nat),
      qs.length = gs.length ∧
      (∀ g ∈ qs, AllowedOp b g.1) ∧
      qs.map Prod.snd = gs.map Prod.snd ∧
      (∀ w, qs.foldl (runTagged b) w = gs.foldl runGate w) := by
  obtain ⟨qs,hq,hop⟩ := lowerBasisGates b gs h
  refine ⟨qs, ?_, hop, ?_, ?_⟩
  · rw [← hq, List.length_map]
  · rw [← hq, List.map_map]; rfl
  · intro w
    rw [← hq, liftGatesRead]

theorem taggedTwoInputs (b : TaggedBasis Op) (gs : List SemGate)
    (h : ∀ g ∈ gs, InBinaryBasis g ∧ g.2.length ≤ 2) :
    ∃ qs : List (Op × List Nat),
      qs.length = gs.length ∧ (∀ g ∈ qs, AllowedOp b g.1 ∧ g.2.length ≤ 2) ∧
      (∀ w, qs.foldl (runTagged b) w = gs.foldl runGate w) := by
  obtain ⟨qs,hq,hop⟩ := lowerBasisGates b gs (fun g hg => (h g hg).1)
  refine ⟨qs,by rw [← hq, List.length_map],?_,?_⟩
  · intro g hg
    refine ⟨hop g hg,?_⟩
    have hmem : liftGate b g ∈ gs := hq ▸ List.mem_map.mpr ⟨g,hg,rfl⟩
    exact (h _ hmem).2
  · intro w; rw [← hq, liftGatesRead]

#print axioms exactTaggedBridge
#print axioms taggedTwoInputs


theorem taggedNumericFooling (b : TaggedBasis Op) (e a m : Nat) (table : List Bool)
    (test : List (Op × List Nat)) (out : Nat) (q : Int)
    (hq : 8 * Int.ofNat (outputSlots a m) ≤ q)
    (hd : ∀ g ∈ test, AllowedOp b g.1 ∧ g.2.length ≤ 2)
    (prime : ∃ P, primeBase e a m < P ∧ P ≤ 2*primeBase e a m ∧ PrimeByDivisors P)
    (hard :
      let ell := e*(m+1)
      ∀ (c : List (Op × List Nat)),
        c.length ≤ (outputSlots a m)*(5*2^(2*a))+2*test.length+4 →
        (∀ g ∈ c, AllowedOp b g.1 ∧ g.2.length ≤ 2) →
        q * (2 * Int.ofNat (indexedAccept ell (fun x =>
          wire (c.foldl (runTagged b) x) (ell+c.length-1) == table.getD (addressValue x) false))) ≤
          (q+2) * Int.ofNat (2^ell)) :
    let d := seedMultiplier e a * (m*m+1)
    let n := outputSlots a m
    let Δ := scaledEndpointDifference n d (nwExecutable e a table)
      (fun r => wire (test.foldl (runTagged b) r) out)
    8 * (Δ.natAbs : Int) ≤ (2:Int)^d * (2:Int)^n := by
  have ht : ∀ g ∈ test.map (liftGate b), InBinaryBasis g ∧ g.2.length ≤ 2 := by
    intro g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    exact ⟨liftGateBasis b v (hd v hv).1, (hd v hv).2⟩
  have hh := noSmallAgreementImpliesNumericFooling e a m table (test.map (liftGate b)) out q hq ht prime
  have hres := hh (by
    intro ell c hsize hfanin
    obtain ⟨qs,hl,hts,heval⟩ := taggedTwoInputs b c hfanin
    have result := hard qs (by simpa only [hl,List.length_map] using hsize) hts
    simpa only [hl,heval] using result)
  simpa only [liftGatesRead] using hres

#print axioms taggedNumericFooling
end Pilot
