import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace DotSlice
open Finset
variable {α β : Type*} [DecidableEq α]

theorem fixedReadsSound (f : Finset α → β) (Q X Y : Finset α) (k : ℕ)
    (hx : X.card = k) (hy : Y.card = k) (hq : X ∩ Q = Y ∩ Q)
    (hSwap : ∀ (Z : Finset α) (a b : α), Z.card = k →
      a ∈ Z → b ∉ Z → a ∉ Q → b ∉ Q → f (insert b (Z.erase a)) = f Z) :
    f X = f Y := by
  classical
  have work (d : ℕ) : ∀ X' : Finset α, X'.card = k →
      X' ∩ Q = Y ∩ Q → (X' \ Y).card = d → f X' = f Y := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Z hz hzq hd
      by_cases hSub : Z ⊆ Y
      · have he : Z = Y := Finset.eq_of_subset_of_card_le hSub (by omega)
        exact congrArg f he
      · have hSub' : ¬ Y ⊆ Z := by
          intro h
          have he : Y = Z := Finset.eq_of_subset_of_card_le h (by omega)
          subst Y
          exact hSub (Finset.Subset.refl _)
        have hDiffA : ∃ a, a ∈ Z \ Y := by
          by_contra h
          apply hSub
          intro a ha
          by_contra n
          exact h ⟨a, Finset.mem_sdiff.mpr ⟨ha,n⟩⟩
        have hDiffB : ∃ b, b ∈ Y \ Z := by
          by_contra h
          apply hSub'
          intro b hb
          by_contra n
          exact h ⟨b, Finset.mem_sdiff.mpr ⟨hb,n⟩⟩
        obtain ⟨a,ha⟩ := hDiffA
        obtain ⟨b,hb⟩ := hDiffB
        obtain ⟨haZ,haY⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hbY,hbZ⟩ := Finset.mem_sdiff.mp hb
        have haQ : a ∉ Q := by
          intro h
          have t : a ∈ Z ∩ Q := Finset.mem_inter.mpr ⟨haZ,h⟩
          rw [hzq] at t
          exact haY (Finset.mem_inter.mp t).1
        have hbQ : b ∉ Q := by
          intro h
          have t : b ∈ Y ∩ Q := Finset.mem_inter.mpr ⟨hbY,h⟩
          rw [← hzq] at t
          exact hbZ (Finset.mem_inter.mp t).1
        let W := insert b (Z.erase a)
        have hbErase : b ∉ Z.erase a := fun h => hbZ (Finset.mem_erase.mp h).2
        have hw : W.card = k := by
          dsimp [W]
          rw [Finset.card_insert_of_notMem hbErase, Finset.card_erase_add_one haZ, hz]
        have hwq : W ∩ Q = Y ∩ Q := by
          rw [← hzq]
          ext i
          by_cases h : i ∈ Q
          · have hia : i ≠ a := fun e => haQ (e ▸ h)
            have hib : i ≠ b := fun e => hbQ (e ▸ h)
            simp [W,h,hia,hib]
          · simp [W,h]
        have hwd : W \ Y = (Z \ Y).erase a := by
          ext i
          by_cases h : i ∈ Y
          · simp [h]
          · have hib : i ≠ b := fun e => h (e.symm ▸ hbY)
            simp [W,h,hib,and_comm,and_left_comm]
        have small : (W \ Y).card < d := by
          rw [hwd, ← hd]
          exact Finset.card_erase_lt_of_mem ha
        exact (hSwap Z a b hz haZ hbZ haQ hbQ).symm.trans
          (ih (W \ Y).card small W hw hwq rfl)
  exact work (X \ Y).card X hx hq rfl

#print axioms DotSlice.fixedReadsSound
end DotSlice
