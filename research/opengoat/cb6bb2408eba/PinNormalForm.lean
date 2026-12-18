import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Basic

open Finset
namespace TwoColumnPin

private theorem front {α : Type} {a : α} {L : List α} (ha : a ∈ L) :
    ∃ R, L.Perm (a :: R) := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      exact ⟨L, List.Perm.refl _⟩
    · obtain ⟨R, hp⟩ := ih h
      exact ⟨b :: R, (hp.cons b).trans (List.Perm.swap a b R)⟩

private theorem order4 {α : Type} {L : List α} {a b x y : α}
    (ha : a ∈ L) (hb : b ∈ L) (hx : x ∈ L) (hy : y ∈ L)
    (hba : b ≠ a) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hyx : y ≠ x) :
    ∃ R, L.Perm (a :: b :: x :: y :: R) := by
  obtain ⟨R₁, p₁⟩ := front ha
  have hb₁ : b ∈ R₁ := by simpa [hba] using p₁.mem_iff.mp hb
  have hx₁ : x ∈ R₁ := by simpa [hxa] using p₁.mem_iff.mp hx
  have hy₁ : y ∈ R₁ := by simpa [hya] using p₁.mem_iff.mp hy
  obtain ⟨R₂, p₂⟩ := front hb₁
  have hx₂ : x ∈ R₂ := by simpa [hxb] using p₂.mem_iff.mp hx₁
  have hy₂ : y ∈ R₂ := by simpa [hyb] using p₂.mem_iff.mp hy₁
  obtain ⟨R₃, p₃⟩ := front hx₂
  have hy₃ : y ∈ R₃ := by simpa [hyx] using p₃.mem_iff.mp hy₂
  obtain ⟨R, p₄⟩ := front hy₃
  exact ⟨R, p₁.trans ((p₂.trans ((p₃.trans (p₄.cons x)).cons b)).cons a)⟩

set_option maxHeartbeats 600000
theorem generic {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (z : ι → κ → Prop) [DecidableRel z] :
    let c := fun s : Finset ι => univ.filter fun j => ∀ i ∈ s, z i j
    let Z := fun j : κ => univ.filter fun i => z i j
    ∀ (L : List (Finset ι)) (l m : κ) (a b : Finset ι),
    let e := fun j => L.countP fun s => j ∈ c s
    let T := fun j => (L.filter fun s => j ∈ c s).toFinset
    e l = 3 → e m = 3 →
    (T l ∩ T m).card = 2 →
    T l \ T m = {a} → T m \ T l = {b} →
    a ∩ b = ∅ →
    (Z l ∩ Z m) \ (a ∩ b) ⊆ (T l ∩ T m).biUnion id →
    ∃ (x y : Finset ι) (R : List (Finset ι)), L.Perm (a :: b :: x :: y :: R) ∧
      (l ∈ c a ∧ m ∉ c a ∧ m ∈ c b ∧ l ∉ c b) ∧
      (∀ s ∈ R, l ∉ c s ∧ m ∉ c s) ∧
      x ∪ y = Z l ∩ Z m ∧ c x ∩ c y = c (Z l ∩ Z m) ∧ x.card ≤ y.card := by
  intro c Z L l m a b e T hel hem htwo ha hb hempty hc
  have memT (s : Finset ι) (j : κ) : s ∈ T j ↔ s ∈ L ∧ j ∈ c s := by
    simp [T]
  obtain ⟨x, y, hxy, hp⟩ := Finset.card_eq_two.mp htwo
  have hax : a ∈ T l ∧ a ∉ T m :=
    Finset.mem_sdiff.mp (show a ∈ T l \ T m by rw [ha]; simp)
  have hbx : b ∈ T m ∧ b ∉ T l :=
    Finset.mem_sdiff.mp (show b ∈ T m \ T l by rw [hb]; simp)
  have hxx : x ∈ T l ∧ x ∈ T m :=
    Finset.mem_inter.mp (show x ∈ T l ∩ T m by rw [hp]; simp)
  have hyy : y ∈ T l ∧ y ∈ T m :=
    Finset.mem_inter.mp (show y ∈ T l ∩ T m by rw [hp]; simp)
  have hL : a ∈ L := ((memT a l).mp hax.1).1
  have hM : b ∈ L := ((memT b m).mp hbx.1).1
  have fal : l ∈ c a := ((memT a l).mp hax.1).2
  have fam : m ∉ c a := fun h => hax.2 ((memT a m).mpr ⟨hL,h⟩)
  have fbm : m ∈ c b := ((memT b m).mp hbx.1).2
  have fbl : l ∉ c b := fun h => hbx.2 ((memT b l).mpr ⟨hM,h⟩)
  have fxl : l ∈ c x := ((memT x l).mp hxx.1).2
  have fxm : m ∈ c x := ((memT x m).mp hxx.2).2
  have fyl : l ∈ c y := ((memT y l).mp hyy.1).2
  have fym : m ∈ c y := ((memT y m).mp hyy.2).2
  obtain ⟨R, hr⟩ := order4 hL hM ((memT x l).mp hxx.1).1 ((memT y l).mp hyy.1).1
    (by intro h; exact hbx.2 (h.symm ▸ hax.1))
    (by intro h; exact hax.2 (h ▸ hxx.2))
    (by intro h; exact hbx.2 (h ▸ hxx.1))
    (by intro h; exact hax.2 (h ▸ hyy.2))
    (by intro h; exact hbx.2 (h ▸ hyy.1)) hxy.symm
  have hl := hr.countP_eq (p := fun s => decide (l ∈ c s))
  have hm := hr.countP_eq (p := fun s => decide (m ∈ c s))
  change (L.countP fun s => decide (l ∈ c s)) = 3 at hel
  change (L.countP fun s => decide (m ∈ c s)) = 3 at hem
  rw [hel] at hl
  rw [hem] at hm
  simp only [List.countP_cons, fal, fam, fbl, fbm, fxl, fxm, fyl, fym, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] at hl hm
  have hzl : (R.countP fun s => decide (l ∈ c s)) = 0 := by omega
  have hzm : (R.countP fun s => decide (m ∈ c s)) = 0 := by omega
  have ht : ∀ s ∈ R, l ∉ c s ∧ m ∉ c s := by
    intro s hs
    constructor
    · intro h
      exact (List.countP_eq_zero.mp hzl s hs) (by simp [h])
    · intro h
      exact (List.countP_eq_zero.mp hzm s hs) (by simp [h])
  have hu : x ∪ y = Z l ∩ Z m := by
    apply Finset.Subset.antisymm
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_inter.mpr ⟨by simpa [Z] using (show ∀ j ∈ x, z j l from (Finset.mem_filter.mp fxl).2) i hi,
          by simpa [Z] using (show ∀ j ∈ x, z j m from (Finset.mem_filter.mp fxm).2) i hi⟩
      · exact Finset.mem_inter.mpr ⟨by simpa [Z] using (show ∀ j ∈ y, z j l from (Finset.mem_filter.mp fyl).2) i hi,
          by simpa [Z] using (show ∀ j ∈ y, z j m from (Finset.mem_filter.mp fym).2) i hi⟩
    · simpa [hempty, hp] using hc
  have hcc (u v : Finset ι) : c u ∩ c v = c (u ∪ v) := by
    ext j
    simp only [c, mem_inter, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨hf, hg⟩ i (hi | hi)
      · exact hf i hi
      · exact hg i hi
    · intro hf
      exact ⟨fun i hi => hf i (Or.inl hi), fun i hi => hf i (Or.inr hi)⟩
  by_cases hs : x.card ≤ y.card
  · exact ⟨x,y,R,hr,⟨fal,fam,fbm,fbl⟩,ht,hu,by rw [hcc,hu],hs⟩
  · have hswap := ((List.Perm.swap y x R).cons b).cons a
    refine ⟨y,x,R,hr.trans hswap,⟨fal,fam,fbm,fbl⟩,ht,?_,?_,by omega⟩
    · rw [Finset.union_comm,hu]
    · rw [Finset.inter_comm,hcc,hu]

end TwoColumnPin



noncomputable def officialPinNormalForm :=
  let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
  TwoColumnPin.generic (fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false)

#check officialPinNormalForm
#print axioms officialPinNormalForm

