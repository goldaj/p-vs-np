import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/- A finite directed flow with rational capacities and costs. -/
namespace FlowPrices

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def Net (s t : E → V) (x : E → ℚ) (v : V) : ℚ :=
  ∑ e, ((if t e = v then x e else 0) - (if s e = v then x e else 0))

def Primal (s t : E → V) (b : V → ℚ) (u x : E → ℚ) : Prop :=
  (∀ v, Net s t x v = b v) ∧ (∀ e, 0 ≤ x e ∧ x e ≤ u e)

def Dual (s t : E → V) (c : E → ℚ) (p : V → ℚ) (q : E → ℚ) : Prop :=
  ∀ e, 0 ≤ q e ∧ p (t e) - p (s e) ≤ c e + q e

def Value (b : V → ℚ) (u : E → ℚ) (p : V → ℚ) (q : E → ℚ) : ℚ :=
  (∑ v, b v * p v) - ∑ e, u e * q e

lemma telescope (s t : E → V) (x : E → ℚ) (p : V → ℚ) :
    ∑ v, Net s t x v * p v = ∑ e, x e * (p (t e) - p (s e)) := by
  simp only [Net, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, mul_sub]

variable {s t : E → V} {b : V → ℚ} {u c x : E → ℚ} {p : V → ℚ} {q : E → ℚ}

/-- Exact gap, including the price of unused capacity. -/
theorem gap (hx : Primal s t b u x) (c : E → ℚ) (p : V → ℚ) (q : E → ℚ) :
    (∑ e, c e * x e) - Value b u p q =
    ∑ e, ((c e + q e - (p (t e) - p (s e))) * x e + (u e - x e) * q e) := by
  unfold Value
  have bal : b = Net s t x := (funext hx.1).symm
  rw [bal, telescope, sub_sub_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem weak (hx : Primal s t b u x) (hp : Dual s t c p q) :
    Value b u p q ≤ ∑ e, c e * x e := by
  rw [← sub_nonneg, gap hx]
  exact Finset.sum_nonneg fun e _ => add_nonneg
    (mul_nonneg (sub_nonneg.mpr (hp e).2) (hx.2 e).1)
    (mul_nonneg (sub_nonneg.mpr (hx.2 e).2) (hp e).1)

/-- A positive arc forces zero reduced cost after charging the capacity price.
A positive price forces saturation. These conditions are also sufficient. -/
theorem equality (hx : Primal s t b u x) (hp : Dual s t c p q) :
    (∑ e, c e * x e) = Value b u p q ↔
    ∀ e, (x e = 0 ∨ c e + q e = p (t e) - p (s e)) ∧ (q e = 0 ∨ x e = u e) := by
  rw [← sub_eq_zero, gap hx, Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hp e).2) (hx.2 e).1)
      (mul_nonneg (sub_nonneg.mpr (hx.2 e).2) (hp e).1))]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro e
  rw [add_eq_zero_iff_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (hp e).2) (hx.2 e).1)
    (mul_nonneg (sub_nonneg.mpr (hx.2 e).2) (hp e).1)]
  simp only [mul_eq_zero, sub_eq_zero, or_comm, eq_comm]

theorem optimal (hx : Primal s t b u x) (hp : Dual s t c p q)
    (h : ∀ e, (x e = 0 ∨ c e + q e = p (t e) - p (s e)) ∧ (q e = 0 ∨ x e = u e)) :
    (∀ y, Primal s t b u y → (∑ e, c e * x e) ≤ ∑ e, c e * y e) ∧
    ∀ r d, Dual s t c r d → Value b u r d ≤ Value b u p q := by
  have eq := (equality hx hp).mpr h
  exact ⟨fun _ hy => eq.le.trans (weak hy hp), fun _ _ hr => (weak hx hr).trans eq.le⟩

end FlowPrices

/- A finite system of difference inequalities. The relation R records
realizable changes of flow. Composition adds costs. Closing a walk can
never give a negative cost at an optimum. -/

namespace FlowPrices

variable {V E : Type*}

private lemma between (L U : Finset ℚ) (ok : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ r : ℚ, (∀ l ∈ L, l ≤ r) ∧ ∀ u ∈ U, r ≤ u := by
  by_cases h : L.Nonempty
  · exact ⟨L.max' h, fun l hl => Finset.le_max' _ l hl, ok _ (Finset.max'_mem L h)⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  by_cases k : U.Nonempty
  · exact ⟨U.min' k, by simp, fun u hu => Finset.min'_le _ u hu⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp k]
  exact ⟨0, by simp⟩

/-- Eliminate one vertex. Every lower bound on its potential must be
below every upper bound. This is precisely a two-arc shortcut. -/
theorem potentials (R : V → V → ℚ → Prop)
    (close : ∀ i c, R i i c → 0 ≤ c)
    (comp : ∀ i j k c d, R i j c → R j k d → R i k (c+d))
    (S : Finset V) (F : Finset (V × V × ℚ))
    (valid : ∀ a ∈ F, R a.1 a.2.1 a.2.2)
    (inside : ∀ a ∈ F, a.1 ∈ S ∧ a.2.1 ∈ S) :
    ∃ p : V → ℚ, ∀ a ∈ F, p a.2.1 ≤ p a.1 + a.2.2 := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨fun _ => 0, fun a ha => (Finset.notMem_empty _ (inside a ha).1).elim⟩
  | @insert v T hvt ih =>
    let pairs := (F ×ˢ F).filter fun z => z.1.2.1 = v ∧ z.2.1 = v
    let join := fun z : (V × V × ℚ) × (V × V × ℚ) => (z.1.1, z.2.2.1, z.1.2.2 + z.2.2.2)
    let G := (F ∪ pairs.image join).filter fun a => a.1 ∈ T ∧ a.2.1 ∈ T
    have sound (a) (ha : a ∈ G) : R a.1 a.2.1 a.2.2 := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with h | h
      · exact valid a h
      obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hbc
      obtain ⟨hb, hc⟩ := Finset.mem_product.mp mem
      have rb := valid _ hb
      have rc := valid _ hc
      change b.2.1 = v ∧ c.1 = v at eq
      rw [eq.1] at rb
      rw [eq.2] at rc
      exact comp _ _ _ _ _ rb rc
    obtain ⟨p, hp⟩ := ih G sound (fun _ ha => (Finset.mem_filter.mp ha).2)
    let O := F.filter fun a => a.1 = v ∧ a.2.1 ∈ T
    let I := F.filter fun a => a.1 ∈ T ∧ a.2.1 = v
    let L := O.image fun a => p a.2.1 - a.2.2
    let U := I.image fun a => p a.1 + a.2.2
    have ok (l) (hl : l ∈ L) (u) (hu : u ∈ U) : l ≤ u := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h₁, ht, hv⟩ := Finset.mem_filter.mp ha
      obtain ⟨h₂, hw, hs⟩ := Finset.mem_filter.mp hb
      have hpair : (a,b) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩, hv, hw⟩
      have hjoin : join (a,b) ∈ G := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem join hpair), ht, hs⟩
      have h := hp _ hjoin
      change p b.2.1 ≤ p a.1 + (a.2.2 + b.2.2) at h
      rw [← add_assoc] at h
      exact sub_le_iff_le_add.mpr h
    obtain ⟨r, low, high⟩ := between L U ok
    refine ⟨Function.update p v r, ?_⟩
    rintro ⟨i,j,c⟩ ha
    have hin := inside _ ha
    change i ∈ insert v T ∧ j ∈ insert v T at hin
    change Function.update p v r j ≤ Function.update p v r i + c
    rcases Finset.mem_insert.mp hin.1 with rfl | hi <;>
      rcases Finset.mem_insert.mp hin.2 with rfl | hj
    · exact le_add_of_nonneg_right (close _ _ (valid _ ha))
    · have hne : j ≠ i := fun h => hvt (h ▸ hj)
      rw [Function.update_self, Function.update_of_ne hne]
      have h : (i,j,c) ∈ O := Finset.mem_filter.mpr ⟨ha,rfl,hj⟩
      exact sub_le_iff_le_add.mp (low _ (Finset.mem_image_of_mem _ h))
    · have hne : i ≠ j := fun h => hvt (h ▸ hi)
      rw [Function.update_self, Function.update_of_ne hne]
      have h : (i,j,c) ∈ I := Finset.mem_filter.mpr ⟨ha,hi,rfl⟩
      exact high _ (Finset.mem_image_of_mem _ h)
    · have hne : i ≠ v := fun h => hvt (h ▸ hi)
      have hne' : j ≠ v := fun h => hvt (h ▸ hj)
      rw [Function.update_of_ne hne, Function.update_of_ne hne']
      exact hp (i,j,c) (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha,hi,hj⟩)

end FlowPrices

namespace FlowPrices

variable {V E : Type*} [Fintype E] [DecidableEq V]
variable {s t : E → V} {b : V → ℚ} {u c x : E → ℚ}

/-- One-sided feasibility of the velocity on every tight bound. -/
def Allowed (u x w : E → ℚ) : Prop :=
  ∀ e, (x e = 0 → 0 ≤ w e) ∧ (x e = u e → w e ≤ 0)

def Move (s t : E → V) (u c x : E → ℚ) (i j : V) (a : ℚ) : Prop :=
  ∃ w, Allowed u x w ∧
    (∀ v, Net s t w v = (if j = v then 1 else 0) - (if i = v then 1 else 0)) ∧
    ∑ e, c e * w e = a

private lemma oneEdge {x u z : ℚ} (hx : 0 ≤ x ∧ x ≤ u)
    (hz : (x = 0 → 0 ≤ z) ∧ (x = u → z ≤ 0)) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, 0 ≤ t → t ≤ r → 0 ≤ x + t*z ∧ x + t*z ≤ u := by
  rcases lt_trichotomy z 0 with h | h | h
  · have xp : 0 < x := lt_of_le_of_ne hx.1 (fun e => h.not_ge (hz.1 e.symm))
    refine ⟨x / (-z), div_pos xp (neg_pos.mpr h), fun t ht hr => ?_⟩
    have := (le_div_iff₀ (neg_pos.mpr h)).mp hr
    constructor
    · linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht h.le)).trans hx.2
  · exact ⟨1, zero_lt_one, fun t _ _ => by simpa [h] using hx⟩
  · have up : x < u := lt_of_le_of_ne hx.2 (fun e => h.not_ge (hz.2 e))
    refine ⟨(u-x)/z, div_pos (sub_pos.mpr up) h, fun t ht hr => ?_⟩
    have := (le_div_iff₀ h).mp hr
    exact ⟨add_nonneg hx.1 (mul_nonneg ht h.le), by linarith⟩

omit [Fintype E] in
private lemma stepSize {w : E → ℚ} (hx : ∀ e, 0 ≤ x e ∧ x e ≤ u e)
    (hw : Allowed u x w) (S : Finset E) :
    ∃ r : ℚ, 0 < r ∧ ∀ t : ℚ, 0 ≤ t → t ≤ r →
      ∀ e ∈ S, 0 ≤ x e + t * w e ∧ x e + t * w e ≤ u e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨r, hr, old⟩ := ih
    obtain ⟨l, hl, new⟩ := oneEdge (hx e) (hw e)
    refine ⟨min r l, lt_min hr hl, fun t ht hb j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact new t ht (hb.trans (min_le_right _ _))
    · exact old t ht (hb.trans (min_le_left _ _)) j hj

lemma netStep (s t : E → V) (x w : E → ℚ) (r : ℚ) (v : V) :
    Net s t (fun e => x e + r * w e) v = Net s t x v + r * Net s t w v := by
  unfold Net
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : t e = v <;> by_cases b : s e = v <;> simp [a, b]
  ring

/-- At an optimum every feasible circulation direction has nonnegative cost. -/
lemma closeMove (hx : Primal s t b u x)
    (best : ∀ y, Primal s t b u y → (∑ e, c e * x e) ≤ ∑ e, c e * y e)
    (i : V) (a : ℚ) (h : Move s t u c x i i a) : 0 ≤ a := by
  obtain ⟨w, hw, net, cost⟩ := h
  obtain ⟨r, hr, step⟩ := stepSize hx.2 hw Finset.univ
  let y := fun e => x e + r * w e
  have ok : Primal s t b u y := by
    refine ⟨?_, fun e => step r hr.le le_rfl _ (Finset.mem_univ e)⟩
    intro v
    unfold y
    rw [netStep, net, sub_self, mul_zero, add_zero, hx.1]
  have changeCost : (∑ e, c e * y e) = (∑ e, c e * x e) + r*a := by
    rw [← cost, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold y
    ring
  have he := best y ok
  rw [changeCost] at he
  by_contra! hneg
  have := mul_neg_of_pos_of_neg hr hneg
  linarith

lemma composeMove (i j k : V) (a d : ℚ) (h : Move s t u c x i j a)
    (g : Move s t u c x j k d) : Move s t u c x i k (a+d) := by
  obtain ⟨w, hw, net, rfl⟩ := h
  obtain ⟨z, hz, net', rfl⟩ := g
  refine ⟨fun e => w e + z e, fun e => ⟨fun he => add_nonneg ((hw e).1 he) ((hz e).1 he),
    fun he => add_nonpos ((hw e).2 he) ((hz e).2 he)⟩, ?_, ?_⟩
  · intro v
    have he := netStep s t w z 1 v
    simp only [one_mul, net, net'] at he
    rw [he]
    ring
  · simp only [mul_add, Finset.sum_add_distrib]

private lemma spike (s t : E → V) (u c x : E → ℚ) (e : E) (r : ℚ)
    (lo : x e = 0 → 0 ≤ r) (hi : x e = u e → r ≤ 0) :
    ∃ w, Allowed u x w ∧
      (∀ v, Net s t w v = (if t e = v then r else 0) - (if s e = v then r else 0)) ∧
      (∑ j, c j * w j) = c e * r := by
  classical
  let w := fun j => if e = j then r else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    by_cases h : e = j
    · subst j
      simpa [w] using And.intro lo hi
    · simp [w,h]
  · intro v
    unfold Net
    rw [Finset.sum_eq_single e]
    · simp [w]
    · intro j _ hj
      simp [w,hj.symm]
    · simp
  · simp [w, mul_ite]

lemma forward (s t : E → V) (c : E → ℚ) (e : E) (h : x e < u e) :
    Move s t u c x (s e) (t e) (c e) := by
  obtain ⟨w, hw, net, cost⟩ := spike s t u c x e 1
    (fun _ => zero_le_one) (fun he => (h.ne he).elim)
  exact ⟨w, hw, net, by simpa using cost⟩

lemma backward (s t : E → V) (u c : E → ℚ) (e : E) (h : 0 < x e) :
    Move s t u c x (t e) (s e) (-c e) := by
  obtain ⟨w, hw, net, cost⟩ := spike s t u c x e (-1)
    (fun he => (h.ne' he).elim) (fun _ => by decide)
  refine ⟨w, hw, ?_, by simpa using cost⟩
  intro v
  rw [net]
  by_cases a : t e = v <;> by_cases b : s e = v <;> simp [a, b]

/-- Every optimal feasible rational flow admits exact dual prices. -/
theorem dualAttained [Fintype V] (hx : Primal s t b u x)
    (best : ∀ y, Primal s t b u y → (∑ e, c e * x e) ≤ ∑ e, c e * y e) :
    ∃ p q, Dual s t c p q ∧ (∑ e, c e * x e) = Value b u p q ∧
      ∀ p' q', Dual s t c p' q' → Value b u p' q' ≤ Value b u p q := by
  classical
  let F := (Finset.univ.filter fun e => x e < u e).image fun e => (s e, t e, c e)
  let G := (Finset.univ.filter fun e => 0 < x e).image fun e => (t e, s e, -c e)
  have valid (a) (ha : a ∈ F ∪ G) : Move s t u c x a.1 a.2.1 a.2.2 := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact forward s t c e (Finset.mem_filter.mp he).2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact backward s t u c e (Finset.mem_filter.mp he).2
  obtain ⟨p,hp⟩ := potentials (Move s t u c x) (closeMove hx best) composeMove
    Finset.univ (F ∪ G) valid (by simp)
  have plus (e) (h : x e < u e) : p (t e) ≤ p (s e) + c e := by
    have mem : (s e,t e,c e) ∈ F := Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    exact hp _ (Finset.mem_union_left _ mem)
  have minus (e) (h : 0 < x e) : p (s e) ≤ p (t e) + -c e := by
    have mem : (t e,s e,-c e) ∈ G := Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    exact hp _ (Finset.mem_union_right _ mem)
  let q := fun e => max 0 (p (t e) - p (s e) - c e)
  have dual : Dual s t c p q := by
    intro e
    have hr : p (t e) - p (s e) - c e ≤ q e := le_max_right _ _
    exact ⟨le_max_left _ _, by linarith⟩
  have tight : ∀ e, (x e = 0 ∨ c e + q e = p (t e) - p (s e)) ∧ (q e = 0 ∨ x e = u e) := by
    intro e
    constructor
    · rcases (hx.2 e).1.eq_or_lt with h | h
      · exact Or.inl h.symm
      right
      have := minus e h
      have nn : 0 ≤ p (t e) - p (s e) - c e := by linarith
      unfold q
      rw [max_eq_right nn]
      ring
    · rcases (hx.2 e).2.eq_or_lt with h | h
      · exact Or.inr h
      have := plus e h
      exact Or.inl (max_eq_left (by linarith))
  exact ⟨p, q, dual, (equality hx dual).mpr tight, (optimal hx dual tight).2⟩

end FlowPrices

/- A constructive integer price for separable discrete convex minimization.
No bounded-domain or differentiability assumption is needed. -/
namespace IntegerPrices

def ConvexStep (f : ℤ → ℤ) : Prop :=
  ∀ i j, i ≤ j → f (i+1) - f i ≤ f (j+1) - f j

def ConcaveStep (g : ℤ → ℤ) : Prop :=
  ∀ i j, i ≤ j → g (j+1) - g j ≤ g (i+1) - g i

def price (f g : ℤ → ℤ) (x : ℤ) : ℤ :=
  max (f x - f (x-1)) (g (x+1) - g x)

lemma telescope {h : ℤ → ℤ} {x y : ℤ} (hxy : x ≤ y)
    (step : ∀ i, x ≤ i → i < y → h i ≤ h (i+1)) : h x ≤ h y := by
  have aux (n : ℕ) (hn : x + n ≤ y) : h x ≤ h (x+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (ih (by omega)).trans (step _ (by omega) (by omega))
  have eq : x + ((y - x).toNat : ℤ) = y := by omega
  have ht := aux (y-x).toNat (by omega)
  rwa [eq] at ht

theorem support {f : ℤ → ℤ} (hf : ConvexStep f) {x p : ℤ}
    (lo : f x - f (x-1) ≤ p) (hi : p ≤ f (x+1) - f x) :
    ∀ y, f x - p*x ≤ f y - p*y := by
  intro y
  rcases le_total x y with h | h
  · apply telescope (h := fun i => f i - p*i) h
    intro i hxi _
    have := hf x i hxi
    rw [mul_add, mul_one]
    omega
  · have help : -(f y - p*y) ≤ -(f x - p*x) := by
      apply telescope (h := fun i => -(f i - p*i)) h
      intro i _ hix
      have hh := hf i (x-1) (by omega)
      rw [sub_add_cancel] at hh
      rw [mul_add, mul_one]
      omega
    omega

/-- Two neighbour tests give an explicit common supporting price. -/
theorem common {f g : ℤ → ℤ} (hf : ConvexStep f) (hg : ConcaveStep g)
    {x : ℤ} (left : f x - g x ≤ f (x-1) - g (x-1))
    (right : f x - g x ≤ f (x+1) - g (x+1)) :
    let p := price f g x
    ∀ y, f x - p*x ≤ f y - p*y ∧ g y - p*y ≤ g x - p*x := by
  let p := price f g x
  have ff := hf (x-1) x (by omega)
  have gg := hg (x-1) x (by omega)
  rw [sub_add_cancel] at ff gg
  have h₁ : f x - f (x-1) ≤ p := le_max_left _ _
  have h₂ : g (x+1) - g x ≤ p := le_max_right _ _
  have h₃ : p ≤ f (x+1) - f x := max_le ff (by omega)
  have h₄ : p ≤ g x - g (x-1) := max_le (by omega) gg
  have neg : ConvexStep (fun i => -g i) := by
    intro i j h
    have := hg i j h
    change -g (i+1) - -g i ≤ -g (j+1) - -g j
    omega
  dsimp only
  intro y
  change f x - p*x ≤ f y - p*y ∧ g y - p*y ≤ g x - p*x
  refine ⟨support hf h₁ h₃ y, ?_⟩
  have h := support neg (x := x) (p := -p) (by omega) (by omega) y
  rw [neg_mul, neg_mul] at h
  omega

variable {ι : Type*} [Fintype ι]

def total (f : ι → ℤ → ℤ) (x : ι → ℤ) := ∑ i, f i (x i)
def pairing (p x : ι → ℤ) := ∑ i, p i * x i

/-- Dual variables lower and upper bound the functions after subtracting
the same linear form. Maximizing L - U gives the Fenchel dual. -/
def Feasible (f g : ι → ℤ → ℤ) (p : ι → ℤ) (L U : ℤ) : Prop :=
  ∀ y, L ≤ total f y - pairing p y ∧ total g y - pairing p y ≤ U

theorem weak {f g : ι → ℤ → ℤ} {p : ι → ℤ} {L U : ℤ}
    (h : Feasible f g p L U) (x : ι → ℤ) : L - U ≤ total f x - total g x := by
  obtain ⟨hl, hu⟩ := h x
  omega

/-- Local moves in each coordinate imply global primal and dual attainment.
The price vector is explicit and all its coordinates are integers. -/
theorem separable (f g : ι → ℤ → ℤ) (x : ι → ℤ)
    (hf : ∀ i, ConvexStep (f i)) (hg : ∀ i, ConcaveStep (g i))
    (hl : ∀ i, f i (x i) - g i (x i) ≤ f i (x i - 1) - g i (x i - 1))
    (hr : ∀ i, f i (x i) - g i (x i) ≤ f i (x i + 1) - g i (x i + 1)) :
    let p := fun i => price (f i) (g i) (x i)
    let L := total f x - pairing p x
    let U := total g x - pairing p x
    Feasible f g p L U ∧ L - U = total f x - total g x ∧
    (∀ y, total f x - total g x ≤ total f y - total g y) ∧
    ∀ q l u, Feasible f g q l u → l - u ≤ L - U := by
  let p := fun i => price (f i) (g i) (x i)
  let L := total f x - pairing p x
  let U := total g x - pairing p x
  have tight : L - U = total f x - total g x := by unfold L U; omega
  have ok : Feasible f g p L U := by
    intro y
    unfold L U total pairing
    simp only [← Finset.sum_sub_distrib]
    constructor
    · exact Finset.sum_le_sum fun i _ => (common (hf i) (hg i) (hl i) (hr i) (y i)).1
    · exact Finset.sum_le_sum fun i _ => (common (hf i) (hg i) (hl i) (hr i) (y i)).2
  exact ⟨ok, tight, fun y => tight.ge.trans (weak ok y),
    fun _ _ _ h => (weak h x).trans tight.ge⟩

end IntegerPrices
