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
def Table.constant (b : Bool) : (n : Nat) → Table n
  | 0 => .leaf b
  | n+1 => .fork (Table.constant b n) (Table.constant b n)
@[simp] theorem zero_weight (n : Nat) : (Table.constant false n).weight = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Table.constant, Table.weight, ih]
@[simp] theorem delta_self (a : Table n) : a.delta a = Table.constant false n := by
  induction a with
  | leaf a => cases a <;> rfl
  | fork a b ha hb => simp [Table.delta, Table.constant, ha, hb]
@[simp] theorem zero_delta (a : Table n) : (Table.constant false n).delta a = a := by
  induction a with
  | leaf a => cases a <;> rfl
  | fork a b ha hb => simp [Table.delta, Table.constant, ha, hb]
theorem delta_exchange (a b c d : Table n) :
    (a.delta b).delta (c.delta d) = (a.delta c).delta (b.delta d) := by
  induction a with
  | leaf a =>
    cases b with | leaf b =>
    cases c with | leaf c =>
    cases d with | leaf d =>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | fork a a' ha ha' =>
    cases b with | fork b b' =>
    cases c with | fork c c' =>
    cases d with | fork d d' =>
    simp [Table.delta, ha b c d, ha' b' c' d']
theorem bounded_constant (b : Bool) (n k : Nat) : bounded n k (Table.constant b n) := by
  induction n generalizing b k with
  | zero => trivial
  | succ n ih =>
    cases k with
    | zero => exact ⟨ih b 0, by simp⟩
    | succ k =>
      refine ⟨ih b (k+1), ?_⟩
      rw [delta_self]
      exact ih false k
theorem bounded_delta (n k : Nat) (a b : Table n)
    (ha : bounded n k a) (hb : bounded n k b) : bounded n k (a.delta b) := by
  induction n generalizing k with
  | zero =>
    cases a with | leaf a =>
    cases b with | leaf b =>
    trivial
  | succ n ih =>
    cases a with | fork a c =>
    cases b with | fork b d =>
    cases k with
    | zero =>
      change bounded n 0 a ∧ (a.delta c).weight = 0 at ha
      change bounded n 0 b ∧ (b.delta d).weight = 0 at hb
      have ec := delta_zero a c ha.2
      have ed := delta_zero b d hb.2
      subst c
      subst d
      change bounded n 0 (a.delta b) ∧ ((a.delta b).delta (a.delta b)).weight = 0
      exact ⟨ih 0 a b ha.1 hb.1, by simp⟩
    | succ k =>
      change bounded n (k+1) a ∧ bounded n k (a.delta c) at ha
      change bounded n (k+1) b ∧ bounded n k (b.delta d) at hb
      change bounded n (k+1) (a.delta b) ∧ bounded n k ((a.delta b).delta (c.delta d))
      rw [delta_exchange]
      exact ⟨ih (k+1) a b ha.1 hb.1, ih k (a.delta c) (b.delta d) ha.2 hb.2⟩

/-- A squarefree product with at most k distinct selected coordinates. -/
inductive Monomial : Nat → Nat → Type where
  | unit : Monomial 0 k
  | skip : Monomial n k → Monomial (n+1) k
  | take : Monomial n k → Monomial (n+1) (k+1)
def Monomial.eval : Monomial n k → Table n
  | .unit => .leaf true
  | .skip p => .fork p.eval p.eval
  | .take (n := n) p => .fork (Table.constant false n) p.eval
theorem Monomial.eval_bounded (p : Monomial n k) : bounded n k p.eval := by
  induction p with
  | unit => trivial
  | @skip n k p ih =>
    cases k with
    | zero => exact ⟨ih, by simp⟩
    | succ k =>
      refine ⟨ih, ?_⟩
      rw [delta_self]
      exact bounded_constant false n k
  | @take n k p ih =>
    refine ⟨bounded_constant false n (k+1), ?_⟩
    rw [zero_delta]
    exact ih
def evalPoly {n k : Nat} : List (Monomial n k) → Table n
  | [] => Table.constant false n
  | p :: ps => p.eval.delta (evalPoly ps)
theorem evalPoly_bounded (ps : List (Monomial n k)) : bounded n k (evalPoly ps) := by
  induction ps with
  | nil => exact bounded_constant false n k
  | cons p ps ih => exact bounded_delta n k p.eval (evalPoly ps) p.eval_bounded ih
theorem degree_three_six_min (ps : List (Monomial 6 3)) (w : 0 < (evalPoly ps).weight) :
    8 ≤ (evalPoly ps).weight :=
  six_three _ (evalPoly_bounded ps) w
#print axioms degree_three_six_min
end CubicMinimumWeight
