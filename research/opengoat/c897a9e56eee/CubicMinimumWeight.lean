import Std
namespace CubicMinimumWeight
inductive Table : Nat → Type where
  | leaf : Bool → Table 0
  | fork : Table n → Table n → Table (n+1)
def Table.weight : Table n → Nat
  | .leaf b => if b then 1 else 0
  | .fork a b => a.weight + b.weight
def Table.delta : Table n → Table n → Table n
  | .leaf a, .leaf b => .leaf (Bool.xor a b)
  | .fork a b, .fork c d => .fork (a.delta c) (b.delta d)
theorem delta_le (a b : Table n) : (a.delta b).weight ≤ a.weight + b.weight := by
  induction a with
  | leaf a => cases b with | leaf b => cases a <;> cases b <;> decide
  | fork a c ha hc =>
    cases b with
    | fork b d =>
      have h₁ := ha b
      have h₂ := hc d
      change (a.delta b).weight + (c.delta d).weight ≤ (a.weight + c.weight) + (b.weight + d.weight)
      omega
theorem delta_zero (a b : Table n) (h : (a.delta b).weight = 0) : a = b := by
  induction a with
  | leaf a => cases b with
    | leaf b => cases a <;> cases b <;> simp_all [Table.weight, Table.delta]
  | fork a c ha hc =>
    cases b with
    | fork b d =>
      change (a.delta b).weight + (c.delta d).weight = 0 at h
      rw [ha b (by omega), hc d (by omega)]
def bounded : (n k : Nat) → Table n → Prop
  | 0, _, .leaf _ => True
  | n+1, 0, .fork a b => bounded n 0 a ∧ (a.delta b).weight = 0
  | n+1, k+1, .fork a b => bounded n (k+1) a ∧ bounded n k (a.delta b)
def lower : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => 2 * lower n 0
  | n+1, k+1 => lower n k
theorem lower_step (n k : Nat) : lower (n+1) k ≤ 2 * lower n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [lower]
  | succ n ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact ih k
theorem weight_lower (n k : Nat) (a : Table n) (h : bounded n k a)
    (w : 0 < a.weight) : lower n k ≤ a.weight := by
  induction n generalizing k with
  | zero =>
    cases a with | leaf b => cases b <;> simp_all [lower, Table.weight]
  | succ n ih =>
    cases a with
    | fork a b =>
      cases k with
      | zero =>
        change bounded n 0 a ∧ (a.delta b).weight = 0 at h
        have e := delta_zero a b h.2
        subst b
        change 0 < a.weight + a.weight at w
        have m := ih 0 a h.1 (by omega)
        change 2 * lower n 0 ≤ a.weight + a.weight
        omega
      | succ k =>
        change bounded n (k+1) a ∧ bounded n k (a.delta b) at h
        by_cases z : (a.delta b).weight = 0
        · have e := delta_zero a b z
          subst b
          change 0 < a.weight + a.weight at w
          have m := ih (k+1) a h.1 (by omega)
          have p := lower_step n (k+1)
          change lower (n+1) (k+1) ≤ a.weight + a.weight
          omega
        · have m := ih k (a.delta b) h.2 (by omega)
          have p := delta_le a b
          change lower n k ≤ a.weight + b.weight
          omega
theorem six_three (a : Table 6) (h : bounded 6 3 a) (w : 0 < a.weight) :
    8 ≤ a.weight := weight_lower 6 3 a h w
#print axioms six_three
theorem delta_mod_two (a b : Table n) :
    (a.delta b).weight % 2 = (a.weight + b.weight) % 2 := by
  induction a with
  | leaf a => cases b with | leaf b => cases a <;> cases b <;> decide
  | fork a c ha hc =>
    cases b with
    | fork b d =>
      have h₁ := ha b
      have h₂ := hc d
      change ((a.delta b).weight + (c.delta d).weight) % 2 =
        ((a.weight + c.weight) + (b.weight + d.weight)) % 2
      omega

theorem even_below_dimension (n k : Nat) (a : Table n)
    (h : bounded n k a) (lt : k < n) : a.weight % 2 = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases a with
    | fork a b =>
      cases k with
      | zero =>
        change bounded n 0 a ∧ (a.delta b).weight = 0 at h
        have e := delta_zero a b h.2
        subst b
        change (a.weight + a.weight) % 2 = 0
        omega
      | succ k =>
        change bounded n (k+1) a ∧ bounded n k (a.delta b) at h
        have p := ih k (a.delta b) h.2 (by omega)
        rw [delta_mod_two] at p
        exact p

theorem predicted_count_band (a : Table 6) (h : bounded 6 3 a)
    (band : 64 + 6 * a.weight < 128) :
    64 + 6 * a.weight = 64 ∨ 64 + 6 * a.weight = 112 ∨ 64 + 6 * a.weight = 124 := by
  by_cases z : a.weight = 0
  · omega
  · have m := six_three a h (by omega)
    have p := even_below_dimension 6 3 a h (by decide)
    omega
#print axioms predicted_count_band
end CubicMinimumWeight
