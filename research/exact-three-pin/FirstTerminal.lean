import Lean
namespace FirstTerminal
variable {V : Type} (A S T : V → Prop) (dep : V → V → Prop)
variable (next : V → Option V) (x y : V → Nat) (cutX cutY : Nat)
theorem outsideUnique
    (choose : ∀ v w, next v = some w → dep v w ∧ ¬ A w)
    (base : ∀ v, next v = none → ∀ w, dep v w → A w)
    (respX : ∀ v w, ¬ A v → x v < cutX → dep v w → x w < x v)
    (respY : ∀ v w, ¬ A v → y v < cutY → dep v w → y w < y v)
    (beforeX : ∀ w, A w → x w < cutX → S w)
    (beforeY : ∀ w, A w → y w < cutY → T w)
    (exactBase : ∀ v, (∀ w, dep v w → S w) → (∀ w, dep v w → T w) → S = T)
    (v : V) (outside : ¬ A v) (hx : x v < cutX) (hy : y v < cutY) : S = T := by
  suffices hh : ∀ n : Nat, ∀ z, x z ≤ n → ¬ A z →
      x z < cutX → y z < cutY → S = T by
    exact hh (x v) v (Nat.le_refl _) outside hx hy
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hn hz hzx hzy
    cases h : next z with
    | none =>
      apply exactBase z
      · intro w hw
        exact beforeX w (base z h w hw) (Nat.lt_trans (respX z w hz hzx hw) hzx)
      · intro w hw
        exact beforeY w (base z h w hw) (Nat.lt_trans (respY z w hz hzy hw) hzy)
    | some w =>
      have hw := choose z w h
      have h1 := respX z w hz hzx hw.1
      have h2 := respY z w hz hzy hw.1
      exact ih (x w) (Nat.lt_of_lt_of_le h1 hn) w (Nat.le_refl _) hw.2
        (Nat.lt_trans h1 hzx) (Nat.lt_trans h2 hzy)
end FirstTerminal
