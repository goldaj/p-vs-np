import Mathlib.Data.Int.Notation
import Mathlib.Tactic.SplitIfs

private def inShape (x y : ℤ) : Prop :=
  (y = 0 ∧ 1 ≤ x ∧ x ≤ 2) ∨ (y = 1 ∧ 1 ≤ x ∧ x ≤ 3) ∨
  (y = 2 ∧ 0 ≤ x ∧ x ≤ 3) ∨ (y = 3 ∧ 0 ≤ x ∧ x ≤ 1) ∨
  (y = -1 ∧ 2 ≤ x ∧ x ≤ 3) ∨ (x = 4 ∧ 2 ≤ y ∧ y ≤ 3) ∨
  (y = 4 ∧ -1 ≤ x ∧ x ≤ 0)

private def colour (x y : ℤ) : Fin 5 :=
  if x = 4 then 4 else if x = 0 then 2 else if x = 1 then 0
  else if x = 2 ∧ y ≤ 0 then 3 else 1

-- The two outsourced tips are removed only in this classification step.
private def tile (k : Fin 5) (x y : ℤ) : Prop :=
  if k = 4 then x = 4 ∧ 2 ≤ y ∧ y ≤ 3
  else if k = 2 then x = 0 ∧ 2 ≤ y ∧ y ≤ 4
  else if k = 0 then x = 1 ∧ 0 ≤ y ∧ y ≤ 3
  else if k = 3 then x = 2 ∧ -1 ≤ y ∧ y ≤ 0
  else 2 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 2

private theorem locate (x y : ℤ) (hp : inShape x y)
    (hs : (x,y) ≠ ((3,-1) : ℤ × ℤ)) (hn : (x,y) ≠ ((-1,4) : ℤ × ℤ)) :
    tile (colour x y) x y := by
  simp only [ne_eq, Prod.mk.injEq] at hs hn
  unfold inShape at hp
  unfold colour
  split
  · change x = 4 ∧ 2 ≤ y ∧ y ≤ 3
    omega
  split
  · change x = 0 ∧ 2 ≤ y ∧ y ≤ 4
    omega
  split
  · change x = 1 ∧ 0 ≤ y ∧ y ≤ 3
    omega
  split
  · change x = 2 ∧ -1 ≤ y ∧ y ≤ 0
    omega
  · change 2 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 2
    omega

private theorem inside (k : Fin 5) (x y : ℤ) (h : tile k x y) : inShape x y := by
  unfold inShape
  unfold tile at h
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  split at h
  · omega
  split at h
  · omega
  split at h <;> omega

-- Each tile is a product of two integer intervals.
private theorem between (k : Fin 5) (a b u v x y : ℤ)
    (h : tile k a b) (g : tile k u v)
    (hx : min a u ≤ x) (hx' : x ≤ max a u)
    (hy : min b v ≤ y) (hy' : y ≤ max b v) : tile k x y := by
  unfold tile at *
  split_ifs at h g ⊢ <;> omega

theorem OG.Sea7f6faec2e1fb8d5ef34d5b8d121b97 : let P := fun (p : ℤ × ℤ) ↦ (p.2 = 0 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2) ∨ (p.2 = 1 ∧ 1 ≤ p.1 ∧ p.1 ≤ 3) ∨ (p.2 = 2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 3) ∨ (p.2 = 3 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1) ∨ (p.2 = -1 ∧ 2 ≤ p.1 ∧ p.1 ≤ 3) ∨ (p.1 = 4 ∧ 2 ≤ p.2 ∧ p.2 ≤ 3) ∨ (p.2 = 4 ∧ -1 ≤ p.1 ∧ p.1 ≤ 0); let ok := fun (p q : ℤ × ℤ) ↦ ∀ x y : ℤ, min p.1 q.1 ≤ x → x ≤ max p.1 q.1 → min p.2 q.2 ≤ y → y ≤ max p.2 q.2 → P (x,y); let T := fun (p : ℤ × ℤ) ↦ P p ∧ p ≠ (3,-1) ∧ p ≠ (-1,4); let c := fun (p : ℤ × ℤ) ↦ if p.1 = 4 then (4 : Fin 5) else if p.1 = 0 then 2 else if p.1 = 1 then 0 else if p.1 = 2 ∧ p.2 ≤ 0 then 3 else 1; ∀ p q, T p → T q → c p = c q → ok p q := by
  intro P ok T c p q hp hq he x y hx hx' hy hy'
  have a : tile (c p) p.1 p.2 := locate _ _ hp.1 hp.2.1 hp.2.2
  have b : tile (c q) q.1 q.2 := locate _ _ hq.1 hq.2.1 hq.2.2
  rw [← he] at b
  exact inside _ _ _ (between _ _ _ _ _ _ _ a b hx hx' hy hy')
