import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases

namespace CubicHigh
def hit {B C : Type*} (S Z : Finset C) (F : C → Finset B)
    (b0 : B) (p : B × C) : Prop :=
  p.2 ∈ S ∧ p.1 ∈ F p.2 ∧ (p.1 = b0 ↔ p.2 ∈ Z)

theorem uniform16_hit {B C : Type*} [Fintype B] [DecidableEq B] [DecidableEq C]
    (S Z : Finset C) (F : C → Finset B) (b0 : B) (k : ℕ)
    (hB : Fintype.card B = 8) (hZ : Z.card = 3)
    (hF : ∀ c ∈ S, (F c).card = k)
    (hS : S.card ≤ 8) (hK : k ≤ 8) (hProduct : S.card * k = 16) :
    ∃ p q, hit S Z F b0 p ∧ hit S Z F b0 q ∧ p ≠ q := by
  have hcase : (S.card = 2 ∧ k = 8) ∨ (S.card = 4 ∧ k = 4) ∨
      (S.card = 8 ∧ k = 2) := by
    interval_cases k <;> omega
  have himg := Finset.card_le_card_sdiff_add_card (s := S) (t := Z)
  have hfib (c : C) (hc : c ∈ S) : k ≤ (F c \ {b0}).card + 1 := by
    simpa [hF c hc] using
      (Finset.card_le_card_sdiff_add_card (s := F c) (t := ({b0} : Finset B)))
  rcases hcase with ⟨hs,hk⟩ | ⟨hs,hk⟩ | ⟨hs,hk⟩
  · have full (c : C) (hc : c ∈ S) : ∃ b, hit S Z F b0 (b,c) := by
      have hu : F c = Finset.univ := (F c).eq_univ_of_card (by rw [hF c hc, hk, hB])
      by_cases hz : c ∈ Z
      · exact ⟨b0, hc, by simp [hu], by simp [hz]⟩
      · have hb : 0 < ((Finset.univ : Finset B) \ {b0}).card := by
          have HH := Finset.card_le_card_sdiff_add_card
            (s := (Finset.univ : Finset B)) (t := ({b0} : Finset B))
          simp only [Finset.card_univ, hB, Finset.card_singleton] at HH
          omega
        obtain ⟨b,hb⟩ := Finset.card_pos.mp hb
        have hn : b ≠ b0 := by simpa using (Finset.mem_sdiff.mp hb).2
        exact ⟨b, hc, by simp [hu], by simp [hz,hn]⟩
    obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨b,hb⟩ := full c hc
    obtain ⟨e,he⟩ := full d hd
    exact ⟨(b,c),(e,d),hb,he,fun h => hcd (congrArg Prod.snd h)⟩
  · obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (S \ Z).card by omega)
    obtain ⟨hcS,hcZ⟩ := Finset.mem_sdiff.mp hc
    have hl := hfib c hcS
    obtain ⟨b,hb,e,he,hbe⟩ := Finset.one_lt_card.mp
      (show 1 < (F c \ {b0}).card by omega)
    have mk (x : B) (hx : x ∈ F c \ {b0}) : hit S Z F b0 (x,c) := by
      obtain ⟨hxF,hx0⟩ := Finset.mem_sdiff.mp hx
      have hn : x ≠ b0 := by simpa using hx0
      exact ⟨hcS,hxF,by simp [hcZ,hn]⟩
    exact ⟨(b,c),(e,c),mk b hb,mk e he,fun h => hbe (congrArg Prod.fst h)⟩
  · obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp
      (show 1 < (S \ Z).card by omega)
    have mk (x : C) (hx : x ∈ S \ Z) : ∃ b, hit S Z F b0 (b,x) := by
      obtain ⟨hxS,hxZ⟩ := Finset.mem_sdiff.mp hx
      have hl := hfib x hxS
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (F x \ {b0}).card by omega)
      obtain ⟨hbF,hb0⟩ := Finset.mem_sdiff.mp hb
      have hn : b ≠ b0 := by simpa using hb0
      exact ⟨b,hxS,hbF,by simp [hxZ,hn]⟩
    obtain ⟨b,hb⟩ := mk c hc
    obtain ⟨e,he⟩ := mk d hd
    exact ⟨(b,c),(e,d),hb,he,fun h => hcd (congrArg Prod.snd h)⟩

#print axioms uniform16_hit
end CubicHigh
