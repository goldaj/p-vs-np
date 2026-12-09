/- Auxiliary arithmetic for a derandomized MA verifier. Not a task solution. -/
namespace Pilot

theorem boundedDiscrepancyPreservesMA
    {uniformCross generatedCross common : Nat}
    (hcommon : 0 < common)
    (under : 8 * uniformCross ≤ 8 * generatedCross + common)
    (over : 8 * generatedCross ≤ 8 * uniformCross + common) :
    (2 * common ≤ 3 * uniformCross → common < 2 * generatedCross) ∧
    (3 * uniformCross ≤ common → 2 * generatedCross ≤ common) := by
  constructor <;> intro h <;> omega

theorem existenceOfMajorityWitness
    {Witness : Type} (Valid : Witness → Prop)
    (uniformCross generatedCross : Witness → Nat)
    {common : Nat} (hcommon : 0 < common)
    (err : ∀ w, Valid w →
      8 * uniformCross w ≤ 8 * generatedCross w + common ∧
      8 * generatedCross w ≤ 8 * uniformCross w + common) :
    ((∃ w, Valid w ∧ 2 * common ≤ 3 * uniformCross w) →
      ∃ w, Valid w ∧ common < 2 * generatedCross w) ∧
    ((∀ w, Valid w → 3 * uniformCross w ≤ common) →
      ¬ ∃ w, Valid w ∧ common < 2 * generatedCross w) := by
  constructor
  · intro h
    obtain ⟨w, hv, hu⟩ := h
    have e := err w hv
    exact ⟨w, hv, (boundedDiscrepancyPreservesMA hcommon e.1 e.2).1 hu⟩
  · intro h h'
    obtain ⟨w, hv, hg⟩ := h'
    have e := err w hv
    exact (Nat.not_lt_of_ge ((boundedDiscrepancyPreservesMA hcommon e.1 e.2).2 (h w hv))) hg

#print axioms boundedDiscrepancyPreservesMA
#print axioms existenceOfMajorityWitness
end Pilot
