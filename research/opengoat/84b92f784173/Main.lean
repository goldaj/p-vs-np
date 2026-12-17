import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Sublists

namespace BothStops

abbrev I := Fin 3
abbrev L := Option I × Bool
abbrev W := List L
abbrev V := Fin 9 → ℚ
abbrev F := V →ₗ[ℚ] ℚ
abbrev R := Bool → L → V →ₗ[ℚ] V
abbrev S := Bool → I → F

/-- A triangular family of tests recovers all coefficients of a zero relation. -/
theorem recover {n : ℕ} (a : Fin n → ℚ) (v : Fin n → V)
    (test : ∀ k, ∃ l : F, l (v k) ≠ 0 ∧ (∀ j, j < k → l (v j) = 0) ∧
      ∑ i, a i * l (v i) = 0) : ∀ i, a i = 0 := by
  intro t
  by_contra ht
  let s := Finset.univ.filter (fun k => a k ≠ 0)
  have mem (k : Fin n) : k ∈ s ↔ a k ≠ 0 := by simp [s]
  have hne : s.Nonempty := ⟨t, (mem t).mpr ht⟩
  let k := s.max' hne
  have hk : a k ≠ 0 := (mem k).mp (s.max'_mem hne)
  obtain ⟨l, diag, earlier, heq⟩ := test k
  rw [Finset.sum_eq_single k] at heq
  · exact (mul_ne_zero hk diag) heq
  · intro j _ hj
    by_cases hz : a j = 0
    · rw [hz, zero_mul]
    have hjk : j ≤ k := Finset.le_max' s j ((mem j).mpr hz)
    rw [earlier j (lt_of_le_of_ne hjk hj), mul_zero]
  · simp

/-- Seven marked states plus three colour witnesses cannot have these evaluations.
    First eliminate the witnesses for incompatible colours. Every continuation
    test kills the remaining witness, if any. -/
theorem impossible (a : L) (v : Fin 7 → V) (w : I → V) (C : I → F)
    (diag : ∀ i, C i (w i) ≠ 0)
    (off : ∀ i j, j ≠ i → C i (w j) = 0)
    (wrong : ∀ i, a.1 ≠ some i → ∀ k, C i (v k) = 0)
    (cont : ∀ k, ∃ l : F, l (v k) ≠ 0 ∧ (∀ j, j < k → l (v j) = 0) ∧
      ∀ i, a.1 = some i → l (w i) = 0) : False := by
  let z : Fin 7 ⊕ I → V := Sum.elim v w
  have independent : LinearIndependent ℚ z := by
    apply Fintype.linearIndependent_iff.mpr
    intro b h
    let u k := b (.inl k)
    let t i := b (.inr i)
    have eval (l : F) : (∑ k, u k * l (v k)) + (∑ i, t i * l (w i)) = 0 := by
      simpa only [Fintype.sum_sum_type, map_add, map_sum, map_zero, map_smul,
        smul_eq_mul, z, Sum.elim_inl, Sum.elim_inr] using congrArg (fun y : V => l y) h
    have read (i : I) (h0 : ∀ k, u k * C i (v k) = 0) : t i = 0 := by
      have e := eval (C i)
      rw [Finset.sum_eq_zero (fun k _ => h0 k), zero_add, Finset.sum_eq_single i] at e
      · exact (mul_eq_zero.mp e).resolve_right (diag i)
      · intro j _ hj
        rw [off i j hj, mul_zero]
      · simp
    have gone (i : I) (hi : a.1 ≠ some i) : t i = 0 :=
      read i (fun k => by rw [wrong i hi k, mul_zero])
    have mid : ∀ k, u k = 0 := by
      apply recover u v
      intro k
      obtain ⟨l, d, e, r⟩ := cont k
      refine ⟨l, d, e, ?_⟩
      have h0 : ∑ i, t i * l (w i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : a.1 = some i
        · rw [r i hi, mul_zero]
        · rw [gone i hi, zero_mul]
      simpa only [h0, add_zero] using eval l
    rintro (k | i)
    · exact mid k
    · exact read i (fun k => by rw [mid k, zero_mul])
  have size := independent.fintype_card_le_finrank
  simp [I, V] at size

def phase (w : W) := decide (w.length % 2 = 1)
def go (T : R) (b : Bool) (x : V) (w : W) :=
  w.foldl (fun z e => (!z.1, T z.1 e z.2)) (b,x)
def st (T : R) (x : V) (w : W) := (go T false x w).2
def legal (w : W) :=
  (w.filter fun a => a.1.isNone).length ≤ 1 ∧
  (w.length ≤ 3 ∨ (w.filter fun a => !a.2).length ≤ 2)
def clean (d : I) (w : W) := ∀ e ∈ w, e.2 = true ∨ e.1 = some d
def passN (T : R) (x : V) (C : S) (n : ℕ) :=
  ∀ w : W, legal w → w.length ≤ n → ∀ d, (C (phase w) d (st T x w) ≠ 0 ↔ clean d w)
def mark (p : W) (a : L) (q : W) := p ++ (a :: q)
def pad (p : W) : W := if p.length % 2 = 0 then [] else [(some 0, true)]
def key (i : I) : L := (some i, false)

theorem padLen (p : W) : (pad p).length = p.length % 2 := by
  unfold pad
  split <;> simp only [List.length_nil, List.length_cons] <;> omega

theorem sublegal {v w : W} (h : v.Sublist w) (hw : legal w) : legal v := by
  refine ⟨(h.filter (fun a => a.1.isNone)).length_le.trans hw.1, ?_⟩
  exact hw.2.imp (fun hh => h.length_le.trans hh)
    (fun hh => (h.filter (fun a => !a.2)).length_le.trans hh)

theorem splice (w : W) (a b : ℕ) (hab : a ≤ b) :
    (w.take a ++ w.drop b).Sublist w := by
  have h := (List.take_sublist_take_left (l := w) hab).append_right (w.drop b)
  rw [List.take_append_drop] at h
  exact h

theorem continuation (T : R) (x : V) (f : F) (w : W) (b : Bool) :
    ∃ l : F, ∀ u : W, phase u = b → l (st T x u) = f (st T x (u ++ w)) := by
  have score (w : W) (b : Bool) : ∃ l : F, ∀ z : V, l z = f (go T b z w).2 := by
    induction w generalizing b with
    | nil => exact ⟨f, fun _ => rfl⟩
    | cons a w ih =>
      obtain ⟨l, hl⟩ := ih (!b)
      exact ⟨l.comp (T b a), fun z => hl (T b a z)⟩
  have bit (u : W) (b : Bool) (z : V) :
      (go T b z u).1 = if u.length % 2 = 0 then b else !b := by
    induction u generalizing b z with
    | nil => rfl
    | cons a u ih =>
      change (go T (!b) (T b a z) u).1 = _
      rw [ih, List.length_cons]
      by_cases he : u.length % 2 = 0
      · rw [ite_eq_left he, ite_eq_right (show (u.length + 1) % 2 ≠ 0 by omega)]
      · rw [ite_eq_right he, ite_eq_left (show (u.length + 1) % 2 = 0 by omega), Bool.not_not]
  obtain ⟨l, hl⟩ := score w b
  refine ⟨l, ?_⟩
  intro u hu
  have h : go T false x u = (b, st T x u) := by
    refine Prod.ext ?_ rfl
    rw [bit]
    change (if u.length % 2 = 0 then false else !false) = b
    rw [← hu]
    rcases (show u.length % 2 = 0 ∨ u.length % 2 = 1 by omega) with hz | hz <;>
      simp [phase, hz]
  rw [hl]
  change _ = f (go T false x (u ++ w)).2
  unfold go at h ⊢
  rw [List.foldl_append, h]

/-- In a shortest marked witness, ten even prefix cuts would already
    exhaust more than the ambient dimension. -/
theorem prefixBound (T : R) (x : V) (f : F) (p : W) (a : L) (q : W)
    (ok : legal (mark p a q)) (nz : f (st T x (mark p a q)) ≠ 0)
    (sm : ∀ u : W, legal u → a ∈ u → u.length < (mark p a q).length →
      f (st T x u) = 0) : p.length ≤ 17 := by
  by_contra hlong
  have fits (k : Fin 10) : 2 * k.val ≤ p.length := by omega
  let v : Fin 10 → V := fun k => st T x (p.take (2 * k.val))
  have independent : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hsum
    apply recover c v
    intro k
    let w := p.drop (2 * k.val) ++ (a :: q)
    obtain ⟨l, hl⟩ := continuation T x f w false
    have evalAt (j : Fin 10) :
        l (v j) = f (st T x (p.take (2 * j.val) ++ w)) := by
      apply hl
      unfold phase
      rw [List.length_take, min_eq_left (fits j)]
      simp
    refine ⟨l, ?_, ?_, ?_⟩
    · rw [evalAt]
      dsimp only [w]
      rw [← List.append_assoc, List.take_append_drop]
      exact nz
    · intro j hj
      rw [evalAt]
      apply sm
      · apply sublegal _ ok
        rw [show w = p.drop (2 * k.val) ++ (a :: q) from rfl, ← List.append_assoc]
        exact (splice p _ _ (by omega)).append_right (a :: q)
      · simp [w]
      · simp only [w, mark, List.length_append, List.length_take, List.length_drop,
          List.length_cons]
        omega
    · simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using
        congrArg (fun y : V => l y) hsum
  have hsize := independent.fintype_card_le_finrank
  simp [V] at hsize

/-- Replace a long prefix by a neutral word of the same parity. When the prefix
    has at most one letter, start the samples one pair later instead. This makes
    every continuation strictly shorter when tested on the matching witness. -/
theorem cutoff (T : R) (x : V) (C : S) (pass : passN T x C 30)
    (f : F) (p : W) (a : L) (q : W) (ha : a.2 = false)
    (ok : legal (mark p a q)) (nz : f (st T x (mark p a q)) ≠ 0)
    (sm : ∀ u : W, legal u → a ∈ u → u.length < (mark p a q).length →
      f (st T x u) = 0) : (mark p a q).length ≤ 29 := by
  by_contra long
  have cap := prefixBound T x f p a q ok nz sm
  have len : 30 ≤ p.length + (q.length + 1) := by
    simp only [mark, List.length_append, List.length_cons] at long
    omega
  let cut (k : Fin 7) := 2 * k.val + if p.length ≤ 1 then 2 else 0
  have fits (k : Fin 7) : cut k ≤ q.length ∧ p.length + (cut k + 1) ≤ 30 ∧
      (pad p).length < p.length + cut k := by
    rw [padLen]
    unfold cut
    split <;> omega
  let b := phase (p ++ [a])
  let sample (k : Fin 7) := mark p a (q.take (cut k))
  let witness (i : I) := pad p ++ [key i]
  have atStop (k : Fin 7) : phase (sample k) = b := by
    have e : (sample k).length % 2 = (p ++ [a]).length % 2 := by
      simp only [sample, mark, List.length_append, List.length_cons, List.length_take,
        min_eq_left (fits k).1, List.length_nil]
      unfold cut
      split <;> omega
    unfold b phase
    rw [e]
  have localTest (i j : I) :
      C b i (st T x (witness j)) ≠ 0 ↔ j = i := by
    have e : phase (witness j) = b := by
      simp only [b, phase, witness, List.length_append, List.length_cons, List.length_nil,
        padLen]
      rw [show (p.length % 2 + 1) % 2 = (p.length + 1) % 2 by omega]
    have hw : legal (witness j) := by
      unfold witness pad
      split <;> simp [key, legal]
    have hl : (witness j).length ≤ 30 := by
      simp only [witness, List.length_append, padLen, List.length_cons, List.length_nil]
      omega
    rw [← e, pass _ hw hl]
    unfold witness pad
    split <;> simp [clean, key]
  refine impossible a (fun k => st T x (sample k)) (fun i => st T x (witness i))
    (C b) (fun i => (localTest i i).mpr rfl) ?_ ?_ ?_
  · intro i j hji
    exact Classical.byContradiction fun h => hji ((localTest i j).mp h)
  · intro i hi k
    by_contra h
    have sub : (sample k).Sublist (mark p a q) :=
      ((List.take_sublist (cut k) q).cons_cons a).append_left p
    have hlen : (sample k).length ≤ 30 := by
      simp only [sample, mark, List.length_append, List.length_cons, List.length_take,
        min_eq_left (fits k).1]
      exact (fits k).2.1
    rw [← atStop k] at h
    have hc := (pass _ (sublegal sub ok) hlen i).mp h
    exact hi ((hc a (by simp [sample, mark])).resolve_left (by simp [ha]))
  · intro k
    obtain ⟨l, hl⟩ := continuation T x f (q.drop (cut k)) b
    refine ⟨l, ?_, ?_, ?_⟩
    · rw [hl _ (atStop k)]
      simpa only [sample, mark, List.append_assoc, List.cons_append, List.take_append_drop]
        using nz
    · intro j hj
      rw [hl _ (atStop j)]
      have lt : cut j < cut k := by unfold cut; omega
      apply sm
      · apply sublegal _ ok
        simp only [sample, mark, List.append_assoc, List.cons_append]
        exact ((splice q _ _ lt.le).cons_cons a).append_left p
      · simp [sample, mark]
      · simp only [sample, mark, List.length_append, List.length_cons,
          List.length_take, List.length_drop]
        have := (fits k).1
        omega
    · intro i hi
      have ha' : key i = a := Prod.ext hi.symm ha.symm
      have ep : phase (witness i) = b := by
        simp only [b, phase, witness, List.length_append, List.length_cons, List.length_nil,
          padLen]
        rw [show (p.length % 2 + 1) % 2 = (p.length + 1) % 2 by omega]
      rw [hl _ ep]
      simp only [witness, ha', List.append_assoc, List.cons_append, List.nil_append]
      apply sm
      · have sub : (a :: q.drop (cut k)).Sublist (mark p a q) :=
          ((List.drop_sublist (cut k) q).cons_cons a).trans (List.sublist_append_right p (a :: q))
        have few := (sublegal sub ok).1
        have flags : ((a :: q.drop (cut k)).filter fun e => !e.2).length ≤ 2 := by
          exact (sub.filter (fun e => !e.2)).length_le.trans
            (ok.2.resolve_left (by omega))
        have empty₁ : ((pad p).filter fun e => e.1.isNone) = [] := by
          unfold pad
          split <;> simp
        have empty₂ : ((pad p).filter fun e => !e.2) = [] := by
          unfold pad
          split <;> simp
        refine ⟨?_, Or.inr ?_⟩
        · rw [List.filter_append, empty₁, List.nil_append]
          exact few
        · rw [List.filter_append, empty₂, List.nil_append]
          exact flags
      · simp
      · simp only [mark, List.length_append, List.length_cons, List.length_drop]
        have := fits k
        omega

/-- No longer legal word can be the first failure of rejection. -/
theorem extend (T : R) (x : V) (C : S) (pass : passN T x C 30) (d : I) (f : F)
    (short : ∀ u : W, legal u → u.length ≤ 29 → ¬ clean d u → f (st T x u) = 0)
    (u : W) (hu : legal u) (wrong : ¬ clean d u) : f (st T x u) = 0 := by
  induction u using (measure (fun w : W => w.length)).wf.induction with
  | h u ih =>
    by_contra nz
    have bad : ∃ a ∈ u, a.2 = false ∧ a.1 ≠ some d := by
      by_contra good
      apply wrong
      intro a ha
      by_cases h : a.2 = true
      · exact Or.inl h
      · exact Or.inr (Classical.byContradiction fun hn =>
          good ⟨a, ha, Bool.eq_false_iff.mpr h, hn⟩)
    obtain ⟨a, ha, flag, diff⟩ := bad
    obtain ⟨p, q, e⟩ := List.append_of_mem ha
    subst u
    apply nz
    apply short _ hu _ wrong
    apply cutoff T x C pass f p a q flag hu nz
    intro w hw mem lt
    apply ih w lt hw
    intro cleanW
    exact diff ((cleanW a mem).resolve_left (by simp [flag]))

end BothStops

theorem OG.S56792260224dac2b9e9c25757f86c051 : let I := Fin 3
let L := Option I × Bool
let W := List L
let V := Fin 9 → ℚ
let F := V →ₗ[ℚ] ℚ
let R := Bool → L → V →ₗ[ℚ] V
let S := Bool → I → F
let phase := fun (w : W) ↦ decide (w.length % 2 = 1)
let go := fun (T : R) (b : Bool) (u : V) (w : W) ↦ w.foldl (fun z e ↦ (!z.1, T z.1 e z.2)) (b,u)
let st := fun (T : R) (x : V) (w : W) ↦ (go T false x w).2
let legal := fun (w : W) ↦ (w.filter fun a ↦ a.1.isNone).length ≤ 1 ∧ (w.length ≤ 3 ∨ (w.filter fun a ↦ !a.2).length ≤ 2)
let clean := fun (d : I) (w : W) ↦ ∀ e ∈ w, e.2 = true ∨ e.1 = some d
let passN := fun (T : R) (x : V) (C : S) (n : ℕ) ↦ ∀ w : W, legal w → w.length ≤ n → ∀ d, (C (phase w) d (st T x w) ≠ 0 ↔ clean d w)
let mark := fun (p : W) (a : L) (q : W) ↦ p ++ (a :: q)
let least := fun (T : R) (x : V) (f : F) (p : W) (a : L) (q : W) ↦
  let w := mark p a q
  legal w ∧ f (st T x w) ≠ 0 ∧ ∀ v : W, legal v → a ∈ v → phase v = phase w → v.length + 1 ≤ w.length → f (st T x v) = 0
let pad := fun (p : W) ↦ List.replicate (p.length % 2) ((some (0 : I),true) : L)
let seg := fun (p : W) (a : L) (q : W) (i : ℕ) ↦ mark p a (q.take (2*i))
let H := fun (C : S) (b : Bool) (a : L) ↦ ⨅ i : {i : I // a.1 ≠ some i}, LinearMap.ker (C b i.val)
let sep := fun (C : S) (b : Bool) ↦ ∀ d : I, ∃ y : V, ∀ i : I, C b i y = if i = d then 1 else 0
let marked := fun (a : L) (b : Bool) (w : W) ↦ legal w ∧ phase w = b ∧ a ∈ w
let shortSet := fun (T : R) (x : V) (b : Bool) (a : L) ↦ Set.range (fun w : {w : W // marked a b w ∧ w.length ≤ 29} ↦ st T x w.val)
let allSet := fun (T : R) (x : V) (b : Bool) (a : L) ↦ Set.range (fun w : {w : W // marked a b w} ↦ st T x w.val);

∀ (T : R) (x : V) (C : S), passN T x C 30 → ∀ (d : I) (f : F), ((∀ u : W, legal u → (f (st T x u) ≠ 0 ↔ clean d u)) ↔ ((∀ u : W, legal u → u.length ≤ 29 → ¬ clean d u → f (st T x u) = 0) ∧ ∀ u : W, legal u → clean d u → f (st T x u) ≠ 0)) := by
  intro I L W V F R S phase go st legal clean passN mark least pad seg H sep
    marked shortSet allSet T x C passed d f
  constructor
  · intro spec
    constructor
    · intro u hu _ wrong
      exact Classical.byContradiction fun nz => wrong ((spec u hu).mp nz)
    · intro u hu ok
      exact (spec u hu).mpr ok
  · rintro ⟨short, survives⟩ u hu
    refine ⟨?_, survives u hu⟩
    intro nz
    by_contra wrong
    exact nz (BothStops.extend T x C passed d f short u hu wrong)
