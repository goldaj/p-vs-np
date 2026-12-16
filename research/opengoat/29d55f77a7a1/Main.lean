import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Lean

def masks13 : List Nat :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def rr13 (i : Fin 13) : Fin 25 :=
  ([18,19,19,0,1,8,8,22,17,24,23,14,2] : List (Fin 25)).getD i.val 0
def cc13 (i : Fin 13) : Fin 30 :=
  ([11,7,3,22,15,2,10,28,4,15,21,25,11] : List (Fin 30)).getD i.val 0
def hit13 (x : Fin 25) (y : Fin 30) : Bool := (masks13.getD x.val 0).testBit y.val
def incompatible13 (i j : Fin 13) : Bool :=
  hit13 (rr13 i) (cc13 j) || hit13 (rr13 j) (cc13 i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem noCompatibleTriple13 :
    ∀ i j k : Fin 13, i ≠ j → i ≠ k → j ≠ k →
      incompatible13 i j = true ∨ incompatible13 i k = true ∨ incompatible13 j k = true := by
  decide


def cols13 (S : Finset (Fin 25)) : Finset (Fin 30) :=
  Finset.univ.filter (fun j => ∀ x ∈ S, ¬ (hit13 x j = true))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem pinnedResidual13 : ∀ i : Fin 13,
    ¬ (hit13 (rr13 i) (cc13 i) = true) ∧
    ¬ (rr13 i ∈ ({0,1,5,6,13,23} : Finset (Fin 25)) ∧ cc13 i ∈ cols13 {0,1,5,6,13,23}) ∧
    ¬ (rr13 i ∈ ({0,6} : Finset (Fin 25)) ∧ cc13 i ∈ cols13 {0,6}) := by
  decide

theorem witnessCardLeTwo13 (S : Finset (Fin 25)) :
    ((Finset.univ : Finset (Fin 13)).filter
      (fun w => rr13 w ∈ S ∧ cc13 w ∈ cols13 S)).card ≤ 2 := by
  classical
  by_contra hn
  have ht := (Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hn))
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := ht
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hk' := (Finset.mem_filter.mp hk).2
  have hc : ∀ {p q : Fin 13}, rr13 p ∈ S → cc13 p ∈ cols13 S →
      rr13 q ∈ S → cc13 q ∈ cols13 S → incompatible13 p q = false := by
    intro p q hp hp' hq hq'
    have h₁ : ¬ (hit13 (rr13 p) (cc13 q) = true) :=
      (Finset.mem_filter.mp hq').2 _ hp
    have h₂ : ¬ (hit13 (rr13 q) (cc13 p) = true) :=
      (Finset.mem_filter.mp hp').2 _ hq
    unfold incompatible13
    cases h₃ : hit13 (rr13 p) (cc13 q) <;>
      cases h₄ : hit13 (rr13 q) (cc13 p) <;> simp_all
  rcases noCompatibleTriple13 i j k hij hik hjk with h | h | h
  · rw [hc hi'.1 hi'.2 hj'.1 hj'.2] at h; contradiction
  · rw [hc hi'.1 hi'.2 hk'.1 hk'.2] at h; contradiction
  · rw [hc hj'.1 hj'.2 hk'.1 hk'.2] at h; contradiction

theorem OG.S751f6fd889122d1e3f54007acc018ebf :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let hit := fun (x : Fin 25) (j : Fin 30) => (M.getD x.val 0).testBit j.val = true
    let cols := fun S : Finset (Fin 25) => Finset.univ.filter fun j => ∀ x ∈ S, ¬ hit x j
    let A : Finset (Fin 25) := {0,1,5,6,13,23}
    let B : Finset (Fin 25) := {0,6}
    ∀ k : ℕ, k ≤ 12 → k ≤ 6 → ∀ extra : Fin k → Finset (Fin 25),
      (∀ i, (extra i).Nonempty ∧ (cols (extra i)).Nonempty) →
      ∃ x j, ¬ hit x j ∧ ¬ (x ∈ A ∧ j ∈ cols A) ∧
        ¬ (x ∈ B ∧ j ∈ cols B) ∧ ∀ i, ¬ (x ∈ extra i ∧ j ∈ cols (extra i)) := by
  dsimp only
  intro k _ hk extra _
  classical
  let S : Fin k → Finset (Fin 13) := fun i =>
    Finset.univ.filter (fun w => rr13 w ∈ extra i ∧ cc13 w ∈ cols13 (extra i))
  have hs : ∀ i, (S i).card ≤ 2 := fun i => witnessCardLeTwo13 (extra i)
  by_contra hn
  have hv : ∀ w : Fin 13, ∃ i : Fin k, w ∈ S i := by
    intro w
    by_contra h
    apply hn
    refine ⟨rr13 w, cc13 w, (pinnedResidual13 w).1, (pinnedResidual13 w).2.1,
      (pinnedResidual13 w).2.2, ?_⟩
    intro i hi
    apply h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsub : (Finset.univ : Finset (Fin 13)) ⊆
      (Finset.univ : Finset (Fin k)).biUnion S := by
    intro w _
    obtain ⟨i, hi⟩ := hv w
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hbound := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin k)) S 2
    (fun i _ => hs i)
  have hc := (Finset.card_le_card hsub).trans hbound
  simp at hc
  omega

#print axioms OG.S751f6fd889122d1e3f54007acc018ebf
