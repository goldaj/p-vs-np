import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

/-!
Bridge P8T49. The structural implications use pullbacks to induced
extensions. The two witnesses are explicit labelled graphs. Row i of
each adjacency table stores its neighbours as the set bits of a numeral.
-/

namespace Bridge49

set_option synthInstance.maxSize 512

abbrev VG (V : Type) := {r : V → V → Prop // (∀ {u v}, r u v → r v u) ∧ ∀ x, ¬ r x x}
abbrev NoP8 {V : Type} (G : VG V) :=
  ∀ a b, G.val a b → ∀ c, G.val b c → ¬ G.val a c →
  ∀ d, G.val c d → ¬ G.val a d → ¬ G.val b d →
  ∀ e, G.val d e → ¬ G.val a e → ¬ G.val b e → ¬ G.val c e →
  ∀ f, G.val e f → ¬ G.val a f → ¬ G.val b f → ¬ G.val c f → ¬ G.val d f →
  ∀ g, G.val f g → ¬ G.val a g → ¬ G.val b g → ¬ G.val c g → ¬ G.val d g → ¬ G.val e g →
  ∀ h, G.val g h → ¬ G.val a h → ¬ G.val b h → ¬ G.val c h → ¬ G.val d h → ¬ G.val e h →
    ¬ G.val f h → False
abbrev NoK4 {V : Type} (G : VG V) :=
  ∀ a b c e, G.val a b → G.val a c → G.val a e → G.val b c → G.val b e → G.val c e → False
abbrev NoC5 {V : Type} (G : VG V) :=
  ∀ a b c e f, G.val a b → G.val b c → G.val c e → G.val e f → G.val f a → ¬ G.val a c →
    ¬ G.val a e → ¬ G.val b e → ¬ G.val b f → ¬ G.val c f → False
abbrev Proper {V : Type} (G : VG V) (c : V → Fin 3) := ∀ x y, G.val x y → c x ≠ c y
abbrev Ring7 {V : Type} (G : VG V) (q : Fin 7 → V) := ∀ i j, G.val (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i
abbrev Crit {V : Type} (G : VG V) := ¬ (∃ k : V → Fin 3, Proper G k) ∧
  ∀ v, ∃ k : V → Fin 3, ∀ x y, x ≠ v → y ≠ v → G.val x y → k x ≠ k y
abbrev Emb {W V : Type} (E : VG W) (G : VG V) := ∃ f : W → V, (∀ x y, f x = f y → x = y) ∧ ∀ x y, E.val x y ↔ G.val (f x) (f y)
abbrev Bad (T : (V : Type) → VG V → Prop) {W : Type} (E : VG W) := ∀ (V : Type) (G : VG V), T V G → ¬ Emb E G
abbrev Ext {W : Type} (E : VG W) (K : VG (Option W)) := ∀ x y, K.val (some x) (some y) ↔ E.val x y

abbrev X := Fin 15

abbrev Adj (m : List ℕ) (u v : X) : Prop :=
  (m.getD u.val 0).testBit v.val = true

/-- Adjoin a vertex z to the copy of the small graph in G. -/
def add {W V : Type} (f : W → V) (z : V) : Option W → V
  | none => z
  | some w => f w

def extra {W V : Type} (G : VG V) (f : W → V) (z : V) : VG (Option W) :=
  ⟨fun x y => G.val (add f z x) (add f z y),
    (fun h => G.property.1 h), fun _ => G.property.2 _⟩

section Principles

variable {T : (V : Type) → VG V → Prop} {W V : Type} {E : VG W} {G : VG V}

theorem extend_inj (f : W → V) (hf : ∀ x y, f x = f y → x = y) (z : V)
    (out : ∀ w, f w ≠ z) : ∀ x y, add f z x = add f z y → x = y := by
  intro x y he
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact False.elim (out b he.symm)
  | some a =>
    cases y with
    | none => exact False.elim (out a he)
    | some b => exact congrArg some (hf a b he)

theorem counter (ht : T V G) (f : W → V) (hf : ∀ x y, f x = f y → x = y)
    (z : V) (out : ∀ w, f w ≠ z) : ¬ Bad T (extra G f z) :=
  fun h => h V G ht ⟨add f z, extend_inj f hf z out, fun _ _ => Iff.rfl⟩

/-- Copying an induced obstruction preserves its exclusion. -/
theorem copy {U : Type} {F : VG U} (h : Bad T E) (i : Emb E F) : Bad T F := by
  obtain ⟨f, hf, he⟩ := i
  rintro V G ht ⟨g, hg, hm⟩
  exact h V G ht ⟨fun x => g (f x), fun x y q => hf x y (hg _ _ q),
    fun x y => (he x y).trans (hm _ _)⟩

/-- Deleting a missed vertex gives a colouring to pull back. -/
theorem covers (hc : Crit G) (hn : ¬ ∃ k : W → Fin 3, Proper E k)
    (f : W → V) (he : ∀ x y, E.val x y ↔ G.val (f x) (f y)) :
    ∀ v, ∃ w, f w = v := by
  intro v
  by_contra h
  obtain ⟨k, hk⟩ := hc.2 v
  exact hn ⟨fun x => k (f x), fun x y e =>
    hk _ _ (fun q => h ⟨x, q⟩) (fun q => h ⟨y, q⟩) ((he x y).mp e)⟩

/-- Check the new vertex's trace and then use the induced obstruction. -/
theorem enlarge (K : VG (Option W)) (ext : Ext E K) (h : Bad T K) (j : W → V)
    (hj : ∀ x y, j x = j y → x = y) (he : ∀ x y, E.val x y ↔ G.val (j x) (j y))
    (z : V) (out : ∀ w, j w ≠ z)
    (hz : ∀ w, G.val z (j w) ↔ K.val none (some w)) : Bad T G := by
  apply copy h
  refine ⟨add j z, extend_inj j hj z out, ?_⟩
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (K.property.2 _) (G.property.2 z)
    | some b => exact (hz b).symm
  | some a =>
    cases y with
    | none => exact ⟨fun e => G.property.1 ((hz a).mpr (K.property.1 e)),
        fun e => K.property.1 ((hz a).mp (G.property.1 e))⟩
    | some b => exact (ext a b).trans (he a b)

/-- Fold the copy of S onto the copy of p(S). An outside neighbour
that obstructs the fold would realize one of the excluded extensions. -/
theorem fold (critical : ∀ V G, T V G → Crit G) (S : W → Prop) (p : W → W)
    (nonempty : ∃ x, S x) (away : ∀ x, S x → ¬ S (p x))
    (both : ∀ x y, S x → S y → E.val x y → E.val (p x) (p y))
    (one : ∀ x z, S x → ¬ S z → E.val x z → E.val (p x) z)
    (ban : ∀ K, Ext E K → (∃ u, S u ∧ K.val none (some u) ∧ ¬ K.val none (some (p u))) →
      Bad T K) : Bad T E := by
  classical
  rintro V G ht ⟨f, hf, he⟩
  obtain ⟨u, hu⟩ := nonempty
  have hc := critical V G ht
  obtain ⟨k, hk⟩ := hc.2 (f u)
  let hit (x : V) := ∃ w, S w ∧ f w = x
  have step (a : W) (ha : S a) (z : V) (hz : ¬ hit z)
      (e : G.val (f a) z) : G.val (f (p a)) z := by
    by_cases inside : ∃ b, f b = z
    · obtain ⟨b, rfl⟩ := inside
      exact (he _ _).mp (one a b ha (fun h => hz ⟨b, h, rfl⟩) ((he a b).mpr e))
    · by_contra no
      exact counter ht f hf z (fun b h => inside ⟨b, h⟩)
        (ban (extra G f z) (fun i j => (he i j).symm)
          ⟨a, ha, G.property.1 e, fun h => no (G.property.1 h)⟩)
  let g (x : V) := if h : hit x then f (p h.choose) else x
  have changeAt (a : W) (ha : S a) : g (f a) = f (p a) := by
    have h : hit (f a) := ⟨a, ha, rfl⟩
    unfold g
    rw [dite_eq_left h, hf _ _ h.choose_spec.2]
  have fixed (x) (hx : ¬ hit x) : g x = x := dite_eq_right hx
  have avoids (x) : g x ≠ f u := by
    by_cases h : hit x
    · obtain ⟨a, ha, rfl⟩ := h
      rw [changeAt a ha]
      exact fun q => away a ha ((hf _ _ q).symm ▸ hu)
    · rw [fixed x h]
      exact fun q => h ⟨u, hu, q.symm⟩
  apply hc.1
  refine ⟨fun x => k (g x), ?_⟩
  intro x y e
  apply hk _ _ (avoids x) (avoids y)
  by_cases hx : hit x
  · obtain ⟨a, ha, rfl⟩ := hx
    rw [changeAt a ha]
    by_cases hy : hit y
    · obtain ⟨b, hb, rfl⟩ := hy
      rw [changeAt b hb]
      exact (he _ _).mp (both a b ha hb ((he a b).mpr e))
    · rw [fixed y hy]
      exact step a ha y hy e
  · rw [fixed x hx]
    by_cases hy : hit y
    · obtain ⟨b, hb, rfl⟩ := hy
      rw [changeAt b hb]
      exact G.property.1 (step b hb x hx (G.property.1 e))
    · rw [fixed y hy]
      exact e

/-- Criticality forces every colour on the neighbourhood of the
deleted vertex, even if a particular colour is missing in the copy. -/
theorem forced (hc : Crit G) (v : V) (k : V → Fin 3)
    (hk : ∀ x y, x ≠ v → y ≠ v → G.val x y → k x ≠ k y) (d : Fin 3) :
    ∃ z, G.val v z ∧ k z = d := by
  classical
  by_contra no
  apply hc.1
  refine ⟨fun x => if x = v then d else k x, ?_⟩
  intro x y e
  change (if x = v then d else k x) ≠ (if y = v then d else k y)
  by_cases hx : x = v
  · subst x
    have h : y ≠ v := fun q => G.property.2 _ (q ▸ e)
    rw [ite_eq_left rfl, ite_eq_right h]
    exact fun q => no ⟨y, e, q.symm⟩
  · by_cases hy : y = v
    · subst y
      rw [ite_eq_right hx, ite_eq_left rfl]
      exact fun q => no ⟨x, G.property.1 e, q⟩
    · rw [ite_eq_right hx, ite_eq_right hy]
      exact hk _ _ hx hy e

theorem missing (critical : ∀ V G, T V G → Crit G) (v : W) (c : (W → Fin 3) → Fin 3)
    (miss : ∀ k : W → Fin 3, (∀ x y, x ≠ v → y ≠ v → E.val x y → k x ≠ k y) →
      ∀ w, E.val v w → k w ≠ c k)
    (ban : ∀ K, Ext E K → K.val none (some v) → (∃ k : W → Fin 3,
      (∀ x y, x ≠ v → y ≠ v → E.val x y → k x ≠ k y) ∧
      ∀ w, w ≠ v → K.val none (some w) → k w ≠ c k) → Bad T K) : Bad T E := by
  rintro V G ht ⟨f, hf, he⟩
  have hc := critical V G ht
  obtain ⟨k, hk⟩ := hc.2 (f v)
  let g := fun w => k (f w)
  have hg : ∀ x y, x ≠ v → y ≠ v → E.val x y → g x ≠ g y :=
    fun x y hx hy e => hk _ _ (fun h => hx (hf _ _ h)) (fun h => hy (hf _ _ h))
      ((he _ _).mp e)
  obtain ⟨z, hz, eq⟩ := forced hc (f v) k hk (c g)
  have out (w) : f w ≠ z := by
    intro q
    exact miss g hg w ((he _ _).mpr (q.symm ▸ hz)) ((congrArg k q).trans eq)
  exact counter ht f hf z out
    (ban (extra G f z) (fun x y => (he x y).symm) (G.property.1 hz)
      ⟨g, hg, fun w hw e h => hk _ _ (fun q => hw (hf _ _ q)) (out v).symm
        (G.property.1 e) (h.trans eq.symm)⟩)

end Principles


/-- Three colours force the two common neighbours of an edge to agree. -/
theorem tied : ∀ a b u v : Fin 3,
    a ≠ b → a ≠ u → b ≠ u → a ≠ v → b ≠ v → u = v := by decide

-- Put the edge hypotheses immediately after their endpoints to keep
-- the finite checks small.
abbrev cliqueTest (G : VG X) :=
  ∀ a b, G.val a b → ∀ c, G.val a c → G.val b c →
    ∀ d, G.val a d → G.val b d → G.val c d → False

abbrev cycleTest (G : VG X) :=
  ∀ a b, G.val a b → ∀ c, G.val b c → ¬ G.val a c →
    ∀ d, G.val c d → ¬ G.val a d → ¬ G.val b d →
    ∀ e, G.val d e → G.val e a → ¬ G.val b e → ¬ G.val c e → False

theorem noClique (G : VG X) (h : cliqueTest G) : NoK4 G :=
  fun a b c e ab ac ae bc be ce => h a b ab c ac bc e ae be ce

theorem noCycle (G : VG X) (h : cycleTest G) : NoC5 G :=
  fun a b c e f ab bc ce ef fa ac ae be bf cf => h a b ab c bc ac e ce ae be f ef fa bf cf

namespace ExampleA

def mask : List ℕ := [12098, 24709, 138, 16404, 20648, 4176, 12449, 3158, 20993, 20737, 6273, 5249, 3952, 67, 794]

abbrev graph : VG X :=
  ⟨Adj mask, by
    have sym : ∀ i j, Adj mask i j → Adj mask j i := by decide
    exact ⟨fun {i j} => sym i j, by decide⟩⟩

set_option maxHeartbeats 3200000 in
theorem noPath : NoP8 graph := by
  dsimp only [NoP8, graph]
  decide +kernel

theorem impossible : ¬ ∃ k : X → Fin 3, Proper graph k := by
  rintro ⟨k, h⟩
  have e7 : k 7 = k 0 :=
    tied _ _ _ _ (h 10 11 (by decide)) (h 10 7 (by decide)) (h 11 7 (by decide)) (h 10 0 (by decide)) (h 11 0 (by decide))
  have e12 : k 12 = k 0 :=
    tied _ _ _ _ (h 10 11 (by decide)) (h 10 12 (by decide)) (h 11 12 (by decide)) (h 10 0 (by decide)) (h 11 0 (by decide))
  have e14 : k 14 = k 0 :=
    tied _ _ _ _ (h 8 9 (by decide)) (h 8 14 (by decide)) (h 9 14 (by decide)) (h 8 0 (by decide)) (h 9 0 (by decide))
  have h0_2 : k 0 ≠ k 2 := (e7 ▸ h 7 2 (by decide))
  have e13 : k 13 = k 2 :=
    tied _ _ _ _ (h 0 1 (by decide)) (h 0 13 (by decide)) (h 1 13 (by decide)) h0_2 (h 1 2 (by decide))
  have h0_3 : k 0 ≠ k 3 := (e14 ▸ h 14 3 (by decide))
  have e3 : k 3 = k 1 :=
    tied _ _ _ _ h0_2 h0_3 (h 2 3 (by decide)) (h 0 1 (by decide)) (h 2 1 (by decide))
  have h0_4 : k 0 ≠ k 4 := (e7 ▸ h 7 4 (by decide))
  have h1_4 : k 1 ≠ k 4 := (e3 ▸ h 3 4 (by decide))
  have e4 : k 4 = k 2 :=
    tied _ _ _ _ (h 0 1 (by decide)) h0_4 h1_4 h0_2 (h 1 2 (by decide))
  have h5_2 : k 5 ≠ k 2 := (e4 ▸ h 5 4 (by decide))
  have h6_2 : k 6 ≠ k 2 := (e13 ▸ h 6 13 (by decide))
  have h5_0 : k 5 ≠ k 0 := (e12 ▸ h 5 12 (by decide))
  have e2 : k 2 = k 0 :=
    tied _ _ _ _ (h 5 6 (by decide)) h5_2 h6_2 h5_0 (h 6 0 (by decide))
  have h2_0 : k 2 ≠ k 0 := (e7 ▸ h 2 7 (by decide))
  exact h2_0 e2

theorem cliques : NoK4 graph := noClique graph (by
  dsimp only [cliqueTest, graph]
  decide +kernel)

theorem cycles : NoC5 graph := noCycle graph (by
  dsimp only [cycleTest, graph]
  decide +kernel)

/-- Entry (v,x) is the colour of x after deleting v. -/
def colours : List (List (Fin 3)) := [
  [0, 2, 1, 2, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0],
  [0, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 0],
  [0, 1, 0, 2, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 0],
  [0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 0],
  [0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 1, 2, 0, 2, 0],
  [0, 1, 2, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0],
  [0, 1, 2, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0, 2, 0],
  [0, 1, 0, 2, 1, 2, 1, 0, 1, 2, 2, 1, 0, 2, 0],
  [0, 2, 1, 0, 2, 1, 2, 0, 0, 2, 2, 1, 0, 1, 1],
  [0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 1, 2, 0, 2, 2],
  [0, 2, 0, 1, 2, 1, 2, 1, 1, 2, 0, 2, 0, 1, 0],
  [0, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 2, 0],
  [0, 1, 2, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0],
  [0, 2, 1, 2, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0],
  [0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 2, 1, 0, 2, 0]]

def colour (v x : X) : Fin 3 := ((colours.getD v.val []).getD x.val 0)

set_option maxHeartbeats 2400000 in
theorem critical : Crit graph := by
  refine ⟨impossible, ?_⟩
  have h : ∀ v x y, Adj mask x y → x ≠ v → y ≠ v → colour v x ≠ colour v y := by
    decide +kernel
  exact fun v => ⟨colour v, fun x y hx hy e => h v x y e hx hy⟩

def second (i : Fin 7) : X := ([0, 6, 12, 4, 3, 2, 1] : List X).getD i.val 0

theorem witness :
    NoP8 graph ∧ NoK4 graph ∧ NoC5 graph ∧ Crit graph ∧ (Ring7 graph (Fin.castAdd 8) ∧ (∀ x, ∃ j, graph.val x (Fin.castAdd 8 j)) ∧
    ∀ x, (∀ t, graph.val x (Fin.castAdd 8 t) ↔ t = 0) ↔ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11) ∧
  (∃ p : Fin 7 → Fin 15, Ring7 graph p ∧ (∀ x, ∃ j, graph.val x (p j)) ∧
    ∀ x, (∀ t, graph.val x (p t) ↔ t = 0 ∨ t = 2) ↔ x = p 1 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11) ∧
  graph.val 8 9 ∧ ∀ x, graph.val x 8 ∧ graph.val x 9 ↔ x = 0 ∨ x = 12 ∨ x = 14 := by
  refine ⟨noPath, cliques, cycles, critical, ?_⟩
  refine ⟨?_, ⟨second, ?_⟩, ?_⟩ <;> dsimp only [Ring7, graph] <;> decide +kernel

end ExampleA

namespace ExampleB

def mask : List ℕ := [24770, 24581, 6154, 25620, 1064, 26320, 801, 8481, 6336, 16480, 56, 4356, 2308, 171, 555]

abbrev graph : VG X :=
  ⟨Adj mask, by
    have sym : ∀ i j, Adj mask i j → Adj mask j i := by decide
    exact ⟨fun {i j} => sym i j, by decide⟩⟩

set_option maxHeartbeats 3200000 in
theorem noPath : NoP8 graph := by
  dsimp only [NoP8, graph]
  decide +kernel

theorem impossible : ¬ ∃ k : X → Fin 3, Proper graph k := by
  rintro ⟨k, h⟩
  have e8 : k 8 = k 2 :=
    tied _ _ _ _ (h 11 12 (by decide)) (h 11 8 (by decide)) (h 12 8 (by decide)) (h 11 2 (by decide)) (h 12 2 (by decide))
  have e5 : k 5 = k 0 :=
    tied _ _ _ _ (h 7 13 (by decide)) (h 7 5 (by decide)) (h 13 5 (by decide)) (h 7 0 (by decide)) (h 13 0 (by decide))
  have h4_0 : k 4 ≠ k 0 := (e5 ▸ h 4 5 (by decide))
  have h10_0 : k 10 ≠ k 0 := (e5 ▸ h 10 5 (by decide))
  have e3 : k 3 = k 0 :=
    tied _ _ _ _ (h 4 10 (by decide)) (h 4 3 (by decide)) (h 10 3 (by decide)) h4_0 h10_0
  have h0_2 : k 0 ≠ k 2 := (e3 ▸ h 3 2 (by decide))
  have e14 : k 14 = k 2 :=
    tied _ _ _ _ (h 0 1 (by decide)) (h 0 14 (by decide)) (h 1 14 (by decide)) h0_2 (h 1 2 (by decide))
  have h6_2 : k 6 ≠ k 2 := (e8 ▸ h 6 8 (by decide))
  have h9_2 : k 9 ≠ k 2 := (e14 ▸ h 9 14 (by decide))
  have h9_0 : k 9 ≠ k 0 := (e5 ▸ h 9 5 (by decide))
  have e2 : k 2 = k 0 :=
    tied _ _ _ _ (h 6 9 (by decide)) h6_2 h9_2 (h 6 0 (by decide)) h9_0
  have h2_0 : k 2 ≠ k 0 := (e3 ▸ h 2 3 (by decide))
  exact h2_0 e2

theorem cliques : NoK4 graph := noClique graph (by
  dsimp only [cliqueTest, graph]
  decide +kernel)

theorem cycles : NoC5 graph := noCycle graph (by
  dsimp only [cycleTest, graph]
  decide +kernel)

/-- Entry (v,x) is the colour of x after deleting v. -/
def colours : List (List (Fin 3)) := [
  [0, 1, 2, 1, 2, 1, 0, 0, 2, 2, 0, 0, 1, 2, 0],
  [0, 0, 2, 0, 1, 0, 1, 1, 2, 2, 2, 0, 1, 2, 1],
  [0, 1, 0, 0, 1, 0, 2, 1, 0, 1, 2, 2, 1, 2, 2],
  [0, 1, 0, 0, 2, 0, 2, 1, 0, 1, 1, 2, 1, 2, 2],
  [0, 1, 0, 1, 0, 0, 2, 1, 0, 1, 2, 2, 1, 2, 2],
  [0, 1, 2, 1, 2, 0, 1, 1, 2, 0, 0, 0, 1, 2, 2],
  [0, 1, 2, 0, 2, 0, 0, 1, 2, 1, 1, 0, 1, 2, 2],
  [0, 1, 0, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 2, 2],
  [0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 2, 2],
  [0, 1, 2, 0, 2, 0, 1, 1, 2, 0, 1, 0, 1, 2, 2],
  [0, 1, 0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 1, 2, 2],
  [0, 1, 2, 0, 2, 0, 2, 1, 0, 1, 1, 0, 1, 2, 2],
  [0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 2],
  [0, 1, 0, 1, 0, 1, 2, 2, 0, 0, 2, 1, 2, 0, 2],
  [0, 1, 2, 0, 2, 0, 1, 1, 2, 2, 1, 0, 1, 2, 0]]

def colour (v x : X) : Fin 3 := ((colours.getD v.val []).getD x.val 0)

set_option maxHeartbeats 2400000 in
theorem critical : Crit graph := by
  refine ⟨impossible, ?_⟩
  have h : ∀ v x y, Adj mask x y → x ≠ v → y ≠ v → colour v x ≠ colour v y := by
    decide +kernel
  exact fun v => ⟨colour v, fun x y hx hy e => h v x y e hx hy⟩

theorem witness :
    NoP8 graph ∧ NoK4 graph ∧ NoC5 graph ∧ Crit graph ∧ Ring7 graph (Fin.castAdd 8) ∧ (∀ x, ∃ j, graph.val x (Fin.castAdd 8 j)) ∧
  ∀ x, (∀ t, graph.val x (Fin.castAdd 8 t) ↔ t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 5) ↔ x = 13 ∨ x = 14 := by
  refine ⟨noPath, cliques, cycles, critical, ?_⟩
  dsimp only [Ring7, graph]
  decide +kernel

end ExampleB

end Bridge49

theorem OG.S68fc9aef1a4659d19588cb9ed133473d : let VG (V : Type) := {r : V → V → Prop // (∀ {u v}, r u v → r v u) ∧ ∀ x, ¬ r x x}
let NoP8 {V : Type} (G : VG V) :=
  ∀ a b, G.val a b → ∀ c, G.val b c → ¬ G.val a c →
  ∀ d, G.val c d → ¬ G.val a d → ¬ G.val b d →
  ∀ e, G.val d e → ¬ G.val a e → ¬ G.val b e → ¬ G.val c e →
  ∀ f, G.val e f → ¬ G.val a f → ¬ G.val b f → ¬ G.val c f → ¬ G.val d f →
  ∀ g, G.val f g → ¬ G.val a g → ¬ G.val b g → ¬ G.val c g → ¬ G.val d g → ¬ G.val e g →
  ∀ h, G.val g h → ¬ G.val a h → ¬ G.val b h → ¬ G.val c h → ¬ G.val d h → ¬ G.val e h →
    ¬ G.val f h → False
let NoK4 {V : Type} (G : VG V) :=
  ∀ a b c e, G.val a b → G.val a c → G.val a e → G.val b c → G.val b e → G.val c e → False
let NoC5 {V : Type} (G : VG V) :=
  ∀ a b c e f, G.val a b → G.val b c → G.val c e → G.val e f → G.val f a → ¬ G.val a c →
    ¬ G.val a e → ¬ G.val b e → ¬ G.val b f → ¬ G.val c f → False
let Proper {V : Type} (G : VG V) (c : V → Fin 3) := ∀ x y, G.val x y → c x ≠ c y
let Ring7 {V : Type} (G : VG V) (q : Fin 7 → V) := ∀ i j, G.val (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i
let Crit {V : Type} (G : VG V) := ¬ (∃ k : V → Fin 3, Proper G k) ∧
  ∀ v, ∃ k : V → Fin 3, ∀ x y, x ≠ v → y ≠ v → G.val x y → k x ≠ k y
let Emb {W V : Type} (E : VG W) (G : VG V) := ∃ f : W → V, (∀ x y, f x = f y → x = y) ∧ ∀ x y, E.val x y ↔ G.val (f x) (f y)
let Bad (T : (V : Type) → VG V → Prop) {W : Type} (E : VG W) := ∀ (V : Type) (G : VG V), T V G → ¬ Emb E G
let Ext {W : Type} (E : VG W) (K : VG (Option W)) := ∀ x y, K.val (some x) (some y) ↔ E.val x y
(∀ T : (V : Type) → VG V → Prop, (∀ V G, T V G → Crit G) → ∀ (W : Type) (E : VG W),
  (∀ (U : Type) (F : VG U), Bad T E → Emb E F → Bad T F) ∧
  ((¬ ∃ k : W → Fin 3, Proper E k) → ∀ (V : Type) (G : VG V), T V G → ∀ f : W → V, (∀ x y, E.val x y ↔ G.val (f x) (f y)) → ∀ v, ∃ w, f w = v) ∧
  (∀ K, Ext E K → Bad T K → ∀ (U : Type) (F : VG U) (j : W → U), (∀ x y, j x = j y → x = y) → (∀ x y, E.val x y ↔ F.val (j x) (j y)) →
    ∀ z, (∀ w, j w ≠ z) → (∀ w, F.val z (j w) ↔ K.val none (some w)) → Bad T F) ∧
  (∀ (S : W → Prop) (p : W → W), (∃ x, S x) → (∀ x, S x → ¬ S (p x)) → (∀ x y, S x → S y → E.val x y → E.val (p x) (p y)) →
    (∀ x z, S x → ¬ S z → E.val x z → E.val (p x) z) →
    (∀ K, Ext E K → (∃ u, S u ∧ K.val none (some u) ∧ ¬ K.val none (some (p u))) → Bad T K) → Bad T E) ∧
  ∀ (v : W) (c : (W → Fin 3) → Fin 3), (∀ k : W → Fin 3, (∀ x y, x ≠ v → y ≠ v → E.val x y → k x ≠ k y) → ∀ w, E.val v w → k w ≠ c k) →
    (∀ K, Ext E K → K.val none (some v) → (∃ k : W → Fin 3, (∀ x y, x ≠ v → y ≠ v → E.val x y → k x ≠ k y) ∧
      ∀ w, w ≠ v → K.val none (some w) → k w ≠ c k) → Bad T K) → Bad T E) ∧
(∃ G : VG (Fin 15), NoP8 G ∧ NoK4 G ∧ NoC5 G ∧ Crit G ∧ (Ring7 G (Fin.castAdd 8) ∧ (∀ x, ∃ j, G.val x (Fin.castAdd 8 j)) ∧
    ∀ x, (∀ t, G.val x (Fin.castAdd 8 t) ↔ t = 0) ↔ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11) ∧
  (∃ p : Fin 7 → Fin 15, Ring7 G p ∧ (∀ x, ∃ j, G.val x (p j)) ∧
    ∀ x, (∀ t, G.val x (p t) ↔ t = 0 ∨ t = 2) ↔ x = p 1 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11) ∧
  G.val 8 9 ∧ ∀ x, G.val x 8 ∧ G.val x 9 ↔ x = 0 ∨ x = 12 ∨ x = 14) ∧
∃ G : VG (Fin 15), NoP8 G ∧ NoK4 G ∧ NoC5 G ∧ Crit G ∧ Ring7 G (Fin.castAdd 8) ∧ (∀ x, ∃ j, G.val x (Fin.castAdd 8 j)) ∧
  ∀ x, (∀ t, G.val x (Fin.castAdd 8 t) ↔ t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 5) ↔ x = 13 ∨ x = 14 := by
  refine ⟨?_, ⟨Bridge49.ExampleA.graph, Bridge49.ExampleA.witness⟩,
    ⟨Bridge49.ExampleB.graph, Bridge49.ExampleB.witness⟩⟩
  intro T crit W E
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h i => Bridge49.copy h i
  · exact fun hn V G ht => Bridge49.covers (crit V G ht) hn
  · exact fun K ext bad _ _ => Bridge49.enlarge K ext bad
  · exact Bridge49.fold (E := E) crit
  · exact Bridge49.missing (E := E) crit
