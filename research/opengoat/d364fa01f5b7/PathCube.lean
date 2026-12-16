import Mathlib.Data.List.OfFn

/-!
# Deterministic branching programs

A branching program on input bits is a list of states. State `0` is the start. Each state reads
one input bit and names two successors, one for the bit `false` and one for the bit `true`; a
successor is either another state or one of the two sinks, "output `false`" and "output `true`".
The size of a program is its number of states; the sinks are not counted.

Programs are required to be FORWARD: every successor state has a larger index than the state
that names it, and exists. A path then visits at most `size` states, so evaluation with `size`
steps of fuel is exact. Without this condition a program could loop, and a loop is not a
branching program.

As for circuits (`PEqualNP.CircuitLowerBounds`), an input is a list of bits and a bit position
past its end reads `false`; `HasBPSize` asks that every state read a bit below `n`. The empty
program outputs `false`, so the constant `false` has size zero and the constant `true` has size
one.
-/

namespace PEqualNP.BranchingProgram

/-- A successor: another state, by its index, or a sink with its output. -/
inductive Next where
  /-- Go to the state with this index. -/
  | state (q : ℕ)
  /-- Stop and output this bit. -/
  | out (b : Bool)

/-- A state: the input bit it reads, its successor on `false` and its successor on `true`. -/
structure State where
  /-- The position of the input bit read. -/
  var : ℕ
  /-- The successor when the bit is `false`. -/
  lo : Next
  /-- The successor when the bit is `true`. -/
  hi : Next

/-- A branching program: its states; the start is state `0`. -/
abbrev Program := List State

/-- Run `P` on `x` from state `q` with `fuel` steps; out of fuel or at a missing state, `false`. -/
def Program.run (P : Program) (x : List Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    match P[q]? with
    | none => false
    | some s =>
      match (if x.getD s.var false then s.hi else s.lo) with
      | Next.out b => b
      | Next.state q' => Program.run P x fuel q'

/-- The output of `P` on `x`: run from state `0` with one step per state. -/
def Program.eval (P : Program) (x : List Bool) : Bool :=
  P.run x P.length 0

/-- The size of a program: its number of states. Sinks are not counted. -/
def Program.size (P : Program) : ℕ :=
  P.length

/-- Every successor state of state `i` has an index larger than `i` and below the size. -/
def Program.Forward (P : Program) : Prop :=
  ∀ (i : ℕ) (s : State), P[i]? = some s → ∀ q : ℕ,
    (s.lo = Next.state q ∨ s.hi = Next.state q) → i < q ∧ q < P.length

/-- Every state reads an input bit below `n`. -/
def Program.ReadsBelow (n : ℕ) (P : Program) : Prop :=
  ∀ s ∈ P, s.var < n

/-- The Boolean function `f` on `n` inputs has a branching program with at most `s` states: a
forward program reading only bits below `n`, with at most `s` states, that outputs `f x` on
every input `x`. -/
def HasBPSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ P : Program, P.Forward ∧ P.ReadsBelow n ∧ P.size ≤ s ∧
    ∀ x : Fin n → Bool, P.eval (List.ofFn x) = f x

end PEqualNP.BranchingProgram

/- End unmodified definitions from open-goat/pequalnp-proofs
   lean/PEqualNP/Defs/BranchingProgram.lean, Apache-2.0, see LICENSE.upstream.
   Git blob d17acb70c7bb1b1d54c18b01f615e979d82c9a74.
   The remainder adds the path, subcube and reachability theorems. -/

namespace LabelledPrefixes
open PEqualNP.BranchingProgram

abbrev Lit := ℕ × Bool

def Matches (x : List Bool) (p : List Lit) : Prop :=
  ∀ i b, (i,b) ∈ p → x.getD i false = b

theorem matches_cons {x : List Bool} {i : ℕ} {b : Bool} {p : List Lit} :
    Matches x ((i,b)::p) ↔ x.getD i false = b ∧ Matches x p := by
  constructor
  · intro h
    exact ⟨h i b (by simp), fun j c hj => h j c (List.mem_cons_of_mem _ hj)⟩
  · rintro ⟨h,hh⟩ j c hj
    rcases List.mem_cons.mp hj with e | e
    · cases e
      exact h
    · exact hh j c e

/-- Only true needs a bounds test. False is also the default read. -/
def Consistent (n : ℕ) (p : List Lit) : Prop :=
  ∀ i, (i,true) ∈ p → i < n ∧ (i,false) ∉ p

def pins (n : ℕ) (p : List Lit) (i : Fin n) : Option Bool :=
  if (i.val,true) ∈ p then some true else
    if (i.val,false) ∈ p then some false else none

def Cube {n : ℕ} (a : Fin n → Option Bool) (x : Fin n → Bool) : Prop :=
  ∀ i b, a i = some b → x i = b

theorem inhabited_cube {n : ℕ} (a : Fin n → Option Bool) : ∃ x, Cube a x := by
  refine ⟨fun i => (a i).getD false, ?_⟩
  intro i b h
  simp [h]

theorem fixed_length {n : ℕ} (p : List Lit) (x : Fin n → Bool) :
    Matches (List.ofFn x) p ↔ Consistent n p ∧ Cube (pins n p) x := by
  constructor
  · intro h
    constructor
    · intro i hi
      have ht := h i true hi
      constructor
      · by_contra hn
        simp [List.getD, hn] at ht
      · intro hf
        have hn := h i false hf
        rw [ht] at hn
        cases hn
    · intro i b hb
      have h' : (i.val,b) ∈ p := by
        unfold pins at hb
        split at hb
        · rename_i ht
          cases hb
          exact ht
        · split at hb
          · rename_i hf
            cases hb
            exact hf
          · cases hb
      simpa [List.getD, i.isLt] using h i.val b h'
  · rintro ⟨hc,ha⟩ i b hb
    by_cases hn : i < n
    · have hp : pins n p ⟨i,hn⟩ = some b := by
        cases b with
        | true => simp [pins, hb]
        | false =>
          have ht : (i,true) ∉ p := fun h => (hc i h).2 hb
          simp [pins, ht, hb]
      simpa [List.getD, hn] using ha ⟨i,hn⟩ b hp
    · cases b with
      | false => simp [List.getD, hn]
      | true => exact (hn (hc i hb).1).elim

def dest (s : State) (b : Bool) : Next := if b then s.hi else s.lo

def ExistsAt (P : Program) : Next → Prop
  | .state q => q < P.length
  | .out _ => True

/-- s.var is redundant once the start and the edge bits are known. -/
inductive Route (P : Program) : Next → List Lit → Next → Prop
  | stop {u} (ok : ExistsAt P u) : Route P u [] u
  | hop {q s b p v} (atQ : P[q]? = some s)
      (tail : Route P (dest s b) p v) :
      Route P (.state q) ((s.var,b)::p) v

/-- The selected edge carries the bit actually read, even if lo = hi. -/
inductive Follow (P : Program) (x : List Bool) : Next → List Lit → Next → Prop
  | stop {u} (ok : ExistsAt P u) : Follow P x u [] u
  | hop {q s p v} (atQ : P[q]? = some s)
      (tail : Follow P x (dest s (x.getD s.var false)) p v) :
      Follow P x (.state q) ((s.var,x.getD s.var false)::p) v

variable {P : Program} {u v : Next} {p : List Lit} {x : List Bool}

theorem characterize :
    Follow P x u p v ↔ Route P u p v ∧ Matches x p := by
  constructor
  · intro h
    induction h with
    | stop ho => exact ⟨.stop ho, by simp [Matches]⟩
    | hop h _ ih => exact ⟨.hop h ih.1, matches_cons.mpr ⟨rfl,ih.2⟩⟩
  · rintro ⟨hr, hm⟩
    induction hr with
    | stop ho => exact .stop ho
    | hop h _ ih =>
      obtain ⟨hb, hp⟩ := matches_cons.mp hm
      subst_vars
      exact .hop h (ih hp)

theorem path_cube {n : ℕ} {z : Fin n → Bool} :
    Follow P (List.ofFn z) (.state 0) p v ↔
      Route P (.state 0) p v ∧ Consistent n p ∧ Cube (pins n p) z := by
  rw [characterize, fixed_length]

theorem feasible (n : ℕ) :
    (∃ z : Fin n → Bool, Follow P (List.ofFn z) (.state 0) p v) ↔
      Route P (.state 0) p v ∧ Consistent n p := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨hr,hc,_⟩ := path_cube.mp h
    exact ⟨hr,hc⟩
  · rintro ⟨hr,hc⟩
    obtain ⟨z,hz⟩ := inhabited_cube (pins n p)
    exact ⟨z,path_cube.mpr ⟨hr,hc,hz⟩⟩

/-- Record visited states and actual sinks. A missing state or timeout
    returns false without recording a fictitious state or sink. -/
def runLog (P : Program) (x : List Bool) : ℕ → Next → List Next × Bool
  | _, .out b => ([.out b], b)
  | 0, .state _ => ([], false)
  | t+1, .state q =>
    match P[q]? with
    | none => ([], false)
    | some s =>
      let a := runLog P x t (dest s (x.getD s.var false))
      (.state q :: a.1, a.2)

theorem runLog_output (t q : ℕ) :
    (runLog P x t (.state q)).2 = P.run x t q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    cases hq : P[q]? with
    | none => simp [runLog, Program.run, hq]
    | some s =>
      cases h : dest s (x.getD s.var false) with
      | out b =>
        unfold dest at h
        simp only [runLog, Program.run, hq, dest, h]
      | state r =>
        unfold dest at h
        simp only [runLog, Program.run, hq, dest, h]
        exact ih r

theorem evaluated :
    (runLog P x P.length (.state 0)).2 = P.eval x := runLog_output _ _

theorem from_log {t : ℕ} (h : v ∈ (runLog P x t u).1) :
    ∃ p, Follow P x u p v := by
  induction t generalizing u with
  | zero =>
    cases u with
    | out b =>
      simp [runLog] at h
      subst v
      exact ⟨[], .stop trivial⟩
    | state q => simp [runLog] at h
  | succ t ih =>
    cases u with
    | out b =>
      simp [runLog] at h
      subst v
      exact ⟨[], .stop trivial⟩
    | state q =>
      cases hq : P[q]? with
      | none => simp [runLog,hq] at h
      | some s =>
        simp only [runLog, hq, List.mem_cons] at h
        rcases h with rfl | hv
        · exact ⟨[], .stop (List.getElem?_eq_some_iff.mp hq).choose⟩
        · obtain ⟨p,hp⟩ := ih hv
          exact ⟨_, .hop hq hp⟩

def rank (P : Program) : Next → ℕ
  | .state q => q
  | .out _ => P.length

theorem advances (hf : P.Forward) {q : ℕ} {s : State} (hq : P[q]? = some s)
    (b : Bool) : q < rank P (dest s b) := by
  cases h : dest s b with
  | out _ => exact (List.getElem?_eq_some_iff.mp hq).choose
  | state r =>
    apply (hf q s hq r ?_).1
    cases b
    · exact Or.inl h
    · exact Or.inr h

theorem to_log (hf : P.Forward) (hp : Follow P x u p v) (t : ℕ)
    (fuel : P.length ≤ rank P u + t) : v ∈ (runLog P x t u).1 := by
  induction hp generalizing t with
  | @stop u hok =>
    cases u with
    | out b => simp [runLog]
    | state q =>
      change q < P.length at hok
      cases t with
      | zero => simp [rank] at fuel; omega
      | succ t => simp [runLog, List.getElem?_eq_getElem hok]
  | @hop q s p v hq _ ih =>
    have inc := advances hf hq (x.getD s.var false)
    change P.length ≤ q + t at fuel
    have qlt : q < P.length := (List.getElem?_eq_some_iff.mp hq).choose
    cases t with
    | zero => omega
    | succ t =>
      simp only [runLog, hq, List.mem_cons]
      exact Or.inr (ih t (by omega))

theorem reach_cube (hf : P.Forward) {n : ℕ} {z : Fin n → Bool} :
    v ∈ (runLog P (List.ofFn z) P.length (.state 0)).1 ↔
      ∃ p, Route P (.state 0) p v ∧ Consistent n p ∧ Cube (pins n p) z := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := from_log h
    exact ⟨p,path_cube.mp hp⟩
  · rintro ⟨p,hp⟩
    exact to_log hf (path_cube.mpr hp) P.length (by simp [rank])

theorem progress (hf : P.Forward) (hp : Follow P x u p v) :
    rank P u + p.length ≤ rank P v := by
  induction hp with
  | stop _ => simp
  | @hop q s p v hq _ ih =>
    have inc := advances hf hq (x.getD s.var false)
    change q + (p.length + 1) ≤ rank P v
    omega

theorem unique (hf : P.Forward) (hp : Follow P x u p v)
    {r : List Lit} (hr : Follow P x u r v) : p = r := by
  induction hp generalizing r with
  | stop _ =>
    have ht := progress hf hr
    exact (List.eq_nil_of_length_eq_zero (by omega : r.length = 0)).symm
  | @hop q s p v hq hp ih =>
    cases hr with
    | stop _ =>
      have inc := advances hf hq (x.getD s.var false)
      have ht := progress hf hp
      change rank P _ + _ ≤ q at ht
      omega
    | @hop _ s' p' _ hq' hp' =>
      have he := Option.some.inj (hq.symm.trans hq')
      subst s'
      rw [ih hp']

/-- Each visited vertex, including a real output sink, has a unique
    bit-labelled prefix for the given word. -/
theorem disjoint_union (hf : P.Forward) {n : ℕ} {z : Fin n → Bool} :
    v ∈ (runLog P (List.ofFn z) P.length (.state 0)).1 ↔
      ∃! p, Route P (.state 0) p v ∧ Consistent n p ∧ Cube (pins n p) z := by
  rw [reach_cube hf]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,hp,fun _ hr => unique hf (path_cube.mpr hr) (path_cube.mpr hp)⟩
  · rintro ⟨p,hp,_⟩
    exact ⟨p,hp⟩

end LabelledPrefixes
