import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SimpRw

/- Mobile defects with frozen edge labels. All flow identities hold
   for any additive commutative group. In Z/2 the two orientations
   coincide, so divergence is exactly the incident XOR. -/
namespace MobileDefect
open Finset
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    [AddCommGroup C]

/-- A path may traverse an allowed edge in either direction. -/
inductive Path (u v : E → V) (free : E → Prop) : V → V → Prop where
  | stay (a) : Path u v free a a
  | forward {a} (e) (allow : free e) (p : Path u v free a (u e)) :
      Path u v free a (v e)
  | reverse {a} (e) (allow : free e) (p : Path u v free a (v e)) :
      Path u v free a (u e)

def atV (a : V) (b : C) (x : V) := if a = x then b else 0
def net (u v : E → V) (f : E → C) (x : V) :=
  ∑ e, (atV (u e) (f e) x - atV (v e) (f e) x)
def pulse (e : E) (b : C) (i : E) := if e = i then b else 0

variable {u v : E → V} {free : E → Prop} {s t : V}

theorem point_add (a x : V) (b c : C) :
    atV a (b+c) x = atV a b x + atV a c x := by
  by_cases h : a = x <;> simp [atV,h]

omit [DecidableEq E] in
theorem net_add (f g : E → C) (x : V) :
    net u v (fun e => f e + g e) x = net u v f x + net u v g x := by
  unfold net
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [point_add, point_add]
  abel

theorem single_edge (e : E) (b : C) (x : V) :
    net u v (pulse e b) x = atV (u e) b x - atV (v e) b x := by
  unfold net
  rw [sum_eq_single e]
  · simp [pulse]
  · intro j _ h
    simp [pulse, Ne.symm h, atV]
  · simp

theorem route (p : Path u v free s t) (b : C) :
    ∃ f : E → C, (∀ e, ¬ free e → f e = 0) ∧
      ∀ x, net u v f x = atV s b x - atV t b x := by
  induction p with
  | stay =>
    exact ⟨fun _ => 0, fun _ _ => rfl, fun x => by simp [net, atV]⟩
  | forward e h _ ih =>
    obtain ⟨f,off,eq⟩ := ih
    refine ⟨fun i => f i + pulse e b i, ?_, ?_⟩
    · intro i no
      have ne : e ≠ i := fun z => no (z ▸ h)
      simp [off i no, pulse, ne]
    intro x
    rw [net_add, eq, single_edge]
    abel
  | reverse e h _ ih =>
    obtain ⟨f,off,eq⟩ := ih
    refine ⟨fun i => f i + pulse e (-b) i, ?_, ?_⟩
    · intro i no
      have ne : e ≠ i := fun z => no (z ▸ h)
      simp [off i no, pulse, ne]
    intro x
    have neg (a : V) : atV a (-b) x = -atV a b x := by
      by_cases h : a = x <;> simp [atV, h]
    rw [net_add, eq, single_edge, neg, neg]
    abel

variable [Fintype V]

omit [DecidableEq E] in
theorem net_sum_zero (f : E → C) : (∑ x, net u v f x) = 0 := by
  unfold net
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_sub_distrib]
  simp [atV]

omit [DecidableEq E] in
theorem net_superpose (g : V → E → C) (x : V) :
    net u v (fun e => ∑ y, g y e) x = ∑ y, net u v (g y) x := by
  unfold net
  rw [sum_comm (f := fun y e => atV (u e) (g y e) x - atV (v e) (g y e) x)]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  by_cases a : u e = x <;> by_cases b : v e = x <;> simp [atV, a, b]

/-- Deficits that already vanish require no path. All changes avoid
    every frozen edge. -/
theorem move (a : V → C) (f : E → C) (z : V)
    (can : ∀ y, a y ≠ net u v f y → Path u v free y z) :
    ∃ t : E → C, (∀ i, ¬ free i → t i = f i) ∧
    ∀ x, a x - net u v t x = atV z (∑ y, a y) x := by
  let d (y) := a y - net u v f y
  have one (y) : ∃ h : E → C, (∀ i, ¬ free i → h i = 0) ∧
      ∀ x, net u v h x = atV y (d y) x - atV z (d y) x := by
    by_cases h : a y = net u v f y
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun x => by simp [d, h, atV, net]⟩
    exact route (can y h) (d y)
  choose g off eq using one
  refine ⟨fun e => f e + ∑ y, g y e, ?_, ?_⟩
  · intro e he
    have hg : (∑ y, g y e) = 0 := sum_eq_zero fun y _ => off y e he
    simp only [hg, add_zero]
  · intro x
    rw [net_add, net_superpose]
    simp_rw [eq]
    rw [sum_sub_distrib]
    have fromY : (∑ y, atV y (d y) x) = d x := by simp [atV]
    have toZ : (∑ y, atV z (d y) x) = atV z (∑ y, a y) x := by
      by_cases h : z = x
      · simp only [atV, h, ite_true, d]
        rw [sum_sub_distrib, net_sum_zero, sub_zero]
      · simp [atV, h]
    rw [fromY, toZ]
    dsimp only [d]
    abel

/-- Every pivot label is available. The destination z can be chosen
    inside the next block after deleting the pivot edge. -/
theorem mobile (a : V → C) (e : E) (b : C) (z : V)
    (connected : ∀ y, Path u v (fun i => i ≠ e) y z) :
    ∃ t : E → C, t e = b ∧
    ∀ x, a x - net u v t x = atV z (∑ y, a y) x := by
  obtain ⟨t,off,h⟩ := move a (fun _ => b) z (fun y _ => connected y)
  exact ⟨t,off e (fun ne => ne rfl),h⟩

/-- Every incident tuple carrying the prescribed defect at w extends.
    The path hypothesis concerns only vertices other than w. -/
theorem prescribed_star (a : V → C) (f : E → C) (w z : V)
    (connected : ∀ y, y ≠ w → Path u v (fun i => u i ≠ w ∧ v i ≠ w) y z)
    (wrong : a w - net u v f w = ∑ y, a y) :
    ∃ t : E → C, (∀ i, u i = w ∨ v i = w → t i = f i) ∧
    ∀ x, a x - net u v t x = atV w (∑ y, a y) x := by
  let a' (x) := a x - atV w (∑ y, a y) x
  have zero : (∑ x, a' x) = 0 := by
    unfold a'
    rw [sum_sub_distrib]
    simp [atV]
  have atw : a' w = net u v f w := by
    simp [a', atV, ← wrong]
  have can : ∀ y, a' y ≠ net u v f y →
      Path u v (fun i => u i ≠ w ∧ v i ≠ w) y z := by
    intro y h
    apply connected
    intro e
    exact h (e.symm ▸ atw)
  obtain ⟨t,off,h⟩ := move a' f z can
  refine ⟨t,?_,?_⟩
  · intro i e
    apply off
    intro hi
    exact e.elim hi.1 hi.2
  · intro x
    have e := h x
    rw [zero, show atV z (0:C) x = 0 by simp [atV]] at e
    have m := sub_eq_zero.mp e
    rw [← m]
    dsimp only [a']
    abel

/-- A pure-literal update outside the core only deletes projected
    clauses. If every susceptible clause has a private falsifier, an
    unsatisfiable subset cannot have deleted any of them. -/
theorem rigid {Clause Assignment : Type} (sat : Assignment → Clause → Prop)
    (old new : Clause → Prop) (sub : ∀ c, new c → old c)
    (no_model : ∀ x, ¬ (∀ c, new c → sat x c))
    (essential : ∀ c, old c → ¬ new c → ∃ x, ∀ d, old d → d ≠ c → sat x d) :
    ∀ c, old c → new c := by
  intro c hc
  by_contra hn
  obtain ⟨x,h⟩ := essential c hc hn
  apply no_model x
  intro d hd
  exact h d (sub d hd) (fun e => hn (e ▸ hd))

/-- Arithmetic at a weighted bridge-tree centroid. The exterior has
    at most 3h arms. Deleted edges contribute at most 2q to the sum
    of original arm boundaries. -/
theorem centroid (n d q h : Nat) (hd : 1 ≤ d)
    (arms : n ≤ h + d * (3*h + 2*q)) (room : 6*d^2*(q+1) < n) :
    d*(q+1) < h := by
  by_contra le
  have b : h ≤ d*(q+1) := by omega
  have t := Nat.mul_le_mul_left d (show 3*h + 2*q ≤ 3*(d*(q+1)) + 2*(q+1) from by omega)
  have e : d*(q+1) ≤ d^2*(q+1) :=
    Nat.mul_le_mul_right _ (by
      rw [pow_two]
      simpa using Nat.mul_le_mul_left d hd)
  have k : d*(q+1) + d*(3*(d*(q+1)) + 2*(q+1)) =
      3 * (d^2 * (q+1)) + 3 * (d*(q+1)) := by ring
  have m : 6*d^2*(q+1) = 6 * (d^2 * (q+1)) := by ring
  omega

theorem room_for_linear_depth (n d q : Nat) (hd : 1 ≤ d)
    (big : 12*d^2 < n) (depth : q ≤ n / (12*d^2)) :
    6*d^2*(q+1) < n := by
  have pos : 0 < 12*d^2 := by
    exact Nat.mul_pos (by decide) (Nat.pow_pos hd)
  have h := (Nat.le_div_iff_mul_le pos).mp depth
  have a : 2 * (6*d^2*(q+1)) = q*(12*d^2) + 12*d^2 := by ring
  omega

/- Each decoration admits two complementary words. -/
def line (x y z : Bool) : Bool := !((x == y) && (y == z))
def block (a b c d e f g : Bool) : Bool :=
  line a d e && line a f g && line b d f && line b e g &&
  line c d g && line c e f && (a || b || d)

theorem canonical : ∀ t : Bool, block t t t (!t) (!t) (!t) (!t) = true := by
  decide

theorem equal_ports : ∀ a b c d e f g : Bool,
    block a b c d e f g = true → a = b := by
  decide

/- A sharp collision example. Input labels are ad, bc, pa. Solve on
   the remaining path a-c-d-b-q with the given four vertex charges. -/
def exitBit (a b c d ad bc pa : Bool) : Bool :=
  let ac := a ^^ ad ^^ pa
  let cd := c ^^ ac ^^ bc
  let bd := d ^^ ad ^^ cd
  b ^^ bc ^^ bd

theorem diamond : ∀ a b c d ad bc pa : Bool,
    exitBit a b c d ad bc pa = (pa ^^ a ^^ b ^^ c ^^ d) := by
  decide

/-- Count the inputs for each pair of boundary labels. -/
def both (f : Bool → Nat) := f false + f true
def multiplicity (a b c d left right : Bool) :=
  both fun ad => both fun bc => both fun pa =>
    if pa = left ∧ exitBit a b c d ad bc pa = right then 1 else 0

theorem four_to_one : ∀ a b c d left right : Bool,
    multiplicity a b c d left right =
    if right = (left ^^ a ^^ b ^^ c ^^ d) then 4 else 0 := by
  decide


end MobileDefect
