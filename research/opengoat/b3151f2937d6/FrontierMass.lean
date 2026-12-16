import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace FrontierMass
open Finset

/- Suppose each frontier class c has rank r(c). A node of rank h+k
   distributes its weight among 2^k children of rank h. Different
   children can use different strategies and share terminal classes. -/
variable {A : Type} [Fintype A] [DecidableEq A]

inductive Frontier (r : A → Nat) : Nat → (A → Nat) → Prop where
  | stop (c : A) : Frontier r (r c) (fun d => if d = c then 1 else 0)
  | split (h k : Nat) (m : Fin (2^k) → A → Nat)
      (next : ∀ i, Frontier r h (m i)) :
      Frontier r (h+k) (fun c => ∑ i, m i c)

variable {r : A → Nat} {g : Nat} {count : A → Nat}

theorem mass (s : Frontier r g count) :
    (∑ c, count c * 2^r c) = 2^g := by
  induction s with
  | stop c => simp
  | split h k m _ ih =>
    simp only [sum_mul]
    rw [sum_comm]
    simp_rw [ih]
    simp [pow_add, Nat.mul_comm]

/-- The arithmetic of the exterior graph D.
    b = number of boundary vertices, c = components of D,
    w = number of omitted vertices, e = edges of D.
    r and g are the remaining and original cycle ranks. -/
theorem rank_gap (B b c w e r g beta : Nat)
    (boundary : B ≤ b+2) (two : 2*c ≤ b)
    (components : beta+w+b = e+c) (loss : g+w = r+e) :
    beta + r + (B-1)/2 ≤ g := by omega

theorem many (s : Frontier r g count) (beta : A → Nat) (u : Nat)
    (collision : ∀ c, count c ≤ 2^beta c)
    (gap : ∀ c, beta c + r c + u ≤ g) :
    2^u ≤ Fintype.card A := by
  have bound (c : A) : count c * 2^r c * 2^u ≤ 2^g := by
    calc
      _ ≤ 2^beta c * 2^r c * 2^u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (collision c))
      _ = 2^(beta c + r c + u) := by rw [pow_add,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (gap c)
  have total : (∑ c, count c * 2^r c * 2^u) ≤ ∑ _c : A, 2^g :=
    sum_le_sum (fun c _ => bound c)
  rw [← sum_mul, mass s, sum_const, card_univ, Nat.mul_comm (2^g)] at total
  simp only [nsmul_eq_mul, Nat.cast_id] at total
  exact Nat.le_of_mul_le_mul_right total (Nat.two_pow_pos g)

theorem lower_bound (s : Frontier r g count) (B : Nat)
    (b c w e beta : A → Nat)
    (boundary : ∀ x, B ≤ b x + 2)
    (two : ∀ x, 2*c x ≤ b x)
    (components : ∀ x, beta x + w x + b x = e x + c x)
    (loss : ∀ x, g + w x = r x + e x)
    (collision : ∀ x, count x ≤ 2^beta x) :
    2^((B-1)/2) ≤ Fintype.card A := by
  apply many s beta _ collision
  intro x
  exact rank_gap B _ _ _ _ _ _ _ (boundary x) (two x) (components x) (loss x)

/-- A path of pieces gives a quarter-to-three-quarter prefix
    unless one of the pieces already contains a strict majority. -/
theorem balanced_prefix (n : Nat) (ws : List Nat)
    (large : n < 2*ws.sum) (small : ∀ w ∈ ws, 2*w ≤ n) :
    ∃ a b : List Nat, ws = a ++ b ∧ n ≤ 4*a.sum ∧ 4*a.sum ≤ 3*n := by
  have aux (xs : List Nat) (start : Nat)
      (lo : 4*start < n) (hi : n ≤ 4*(start+xs.sum))
      (bound : ∀ w ∈ xs, 2*w ≤ n) :
      ∃ a b : List Nat, xs = a ++ b ∧ n ≤ 4*(start+a.sum) ∧
        4*(start+a.sum) ≤ 3*n := by
    induction xs generalizing start with
    | nil =>
      simp only [List.sum_nil] at hi
      omega
    | cons w tail ih =>
      have hw := bound w (by simp)
      by_cases endHere : n ≤ 4*(start+w)
      · exact ⟨[w],tail,rfl,by simp; omega,by simp; omega⟩
      simp only [List.sum_cons] at hi
      obtain ⟨a,b,h,l,u⟩ := ih (start+w) (by omega) (by omega)
        (fun v hv => bound v (List.mem_cons_of_mem _ hv))
      refine ⟨w::a,b,by rw [h]; rfl,?_,?_⟩ <;> rw [List.sum_cons] <;> omega
  by_cases z : n = 0
  · exact ⟨[],ws,rfl,by simp [z],by simp [z]⟩
  simpa only [Nat.zero_add] using aux ws 0 (by omega) (by omega) small

/-- If a balanced prefix would use at most two edges of the old
    piece plus b missing incidences, some next piece is a majority. -/
theorem next_piece (n b B : Nat) (ws : List Nat)
    (large : n < 2*ws.sum) (few : b+2 < B)
    (separator : ∀ a c : List Nat, ws = a ++ c → n ≤ 4*a.sum →
      4*a.sum ≤ 3*n → B ≤ b+2) :
    ∃ w ∈ ws, n < 2*w := by
  by_contra h
  have small : ∀ w ∈ ws, 2*w ≤ n :=
    fun w m => Nat.le_of_not_gt (fun z => h ⟨w,m,z⟩)
  obtain ⟨a,c,cut,l,u⟩ := balanced_prefix n ws large small
  exact Nat.not_lt_of_ge (separator a c cut l u) few

/-- On the four-cycle grid, p mixed rows and q mixed columns cost
    at least 2p and 2q edges separately. If both are below t, a
    constant row and column force one colour into their p q boxes. -/
theorem grid_boundary (t p q B : Nat) (row : 2*p ≤ B) (col : 2*q ≤ B)
    (boxes : p < t → q < t → t*t ≤ 4*p*q) : t ≤ B := by
  by_contra h
  have a : 2*p < t := by omega
  have b : 2*q < t := by omega
  have low := boxes (by omega) (by omega)
  have f : 4*p*q = (2*p)*(2*q) := by ring
  have ha := Nat.mul_le_mul_right (2*q) (Nat.le_of_lt a)
  have hb := Nat.mul_lt_mul_of_pos_left b (show 0 < t from by omega)
  omega

end FrontierMass
