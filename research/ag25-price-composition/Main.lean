import Mathlib
import OG.S4064111aa8fa88c5a945961cec0c7a6f
import OG.S22ab4bb1e2ccf1e59c6aa7cf0966f0f5
import OG.S56776cbc9e4df5d9ceae84b04fd58779
import OG.S50f52b3fd74f5c47e0879d560faf8ca0

set_option maxHeartbeats 600000

theorem OG.S9ea9b4b0362eac6c211567f2b036e141 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z : Fin 25 → Fin 30 → Bool := fun i j => ((M.getD i.val 0).testBit j.val).not; let C : Finset (Fin 25) → Finset (Fin 30) := fun T => Finset.univ.filter (fun j => ∀ i ∈ T, z i j = true); let P : Finset (Fin 25) := {3,7,11,15,24}; let good : Finset (Fin 25) → Prop := fun T => 3 ∉ T ∧ T.Nonempty ∧ (C T).Nonempty ∧ ∀ i, (∀ j ∈ C T, z i j = true) → i ∈ T; let R : Finset (Fin 25) := {3,7,11}; let S : Finset (Fin 25) := insert 3 (P.filter (fun i => i ∉ R)); let cost : (Fin 25 → Fin 30 → ℕ) → Finset (Fin 25) → ℕ := fun w T => ∑ i, ∑ j, if i ∈ T ∧ j ∈ C T then w i j else 0; let total : (Fin 25 → Fin 30 → ℕ) → ℕ := fun w => ∑ i, ∑ j, w i j; let marked : Finset (Fin 25) → Prop := fun F => good F ∧ (1 ∈ F ∧ 0 ∈ C F ∧ 12 ∉ F ∧ 13 ∈ C F ∧ 16 ∉ F); let legal : (Fin 25 → Fin 30 → ℕ) → ℕ → Prop := fun w d => (∀ i j, w i j ≠ 0 → z i j = true ∧ ¬(i ∈ ({0,1,5,6,13,23} : Finset (Fin 25)) ∧ j ∈ ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))) ∧ ¬(i ∈ R ∧ j ∈ C R) ∧ ¬(i ∈ S ∧ j ∈ C S)) ∧ (∀ T, good T → cost w T ≤ d); let X : Finset (Fin 25) := {1,4,6,9,17,18}; let Y : Finset (Fin 25) := {1,4,7,8,22,23}; marked X ∧ marked Y ∧ (∃ w : Fin 25 → Fin 30 → ℕ, legal w 4095 ∧ cost w X = 0 ∧ total w = 41291) ∧ (∃ w : Fin 25 → Fin 30 → ℕ, legal w 4095 ∧ cost w Y = 0 ∧ total w = 41335) ∧ ∀ (w : Fin 25 → Fin 30 → ℕ) (d : ℕ), legal w d → 2000000 * total w ≤ 1000000 * (cost w X + cost w Y) + 19653528 * d ∧ total w ≤ max (cost w X) (cost w Y) + 10 * d := by
  dsimp only
  refine And.intro (by decide) (And.intro (by decide) ?_)
  refine And.intro ?_ (And.intro ?_ ?_)
  · first
    | exact OG.S4064111aa8fa88c5a945961cec0c7a6f
    | exact OG.S22ab4bb1e2ccf1e59c6aa7cf0966f0f5
    | exact OG.S56776cbc9e4df5d9ceae84b04fd58779
    | exact OG.S50f52b3fd74f5c47e0879d560faf8ca0
  · first
    | exact OG.S4064111aa8fa88c5a945961cec0c7a6f
    | exact OG.S22ab4bb1e2ccf1e59c6aa7cf0966f0f5
    | exact OG.S56776cbc9e4df5d9ceae84b04fd58779
    | exact OG.S50f52b3fd74f5c47e0879d560faf8ca0
  · intro w d h
    constructor
    · first
      | exact OG.S4064111aa8fa88c5a945961cec0c7a6f w d h
      | exact OG.S22ab4bb1e2ccf1e59c6aa7cf0966f0f5 w d h
      | exact OG.S56776cbc9e4df5d9ceae84b04fd58779 w d h
      | exact OG.S50f52b3fd74f5c47e0879d560faf8ca0 w d h
    · first
      | exact OG.S4064111aa8fa88c5a945961cec0c7a6f w d h
      | exact OG.S22ab4bb1e2ccf1e59c6aa7cf0966f0f5 w d h
      | exact OG.S56776cbc9e4df5d9ceae84b04fd58779 w d h
      | exact OG.S50f52b3fd74f5c47e0879d560faf8ca0 w d h
