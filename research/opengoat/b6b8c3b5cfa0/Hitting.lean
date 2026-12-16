import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/- The two definition excerpts below are from open-goat/pequalnp-proofs
   at 716e8733c6c6f7543863b59418d406f0255bee33 (see LICENSE.upstream).
   Imports narrowed to the declarations needed here. -/
namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

end PEqualNP.CircuitLowerBounds

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

end PEqualNP.MetaComplexity

namespace EvenHitting
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
/-- Relation on individual wires. When mono is false the values must agree. -/
def R (mono a b : Bool) : Prop := (a = true → b = true) ∧ (mono = false → a = b)

def Observes (mono : Bool) (S : Finset ℕ) (x y : List Bool) : Prop :=
  ∀ i ∈ S, R mono (x.getD i false) (y.getD i false)

def Legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def readList (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def value (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

theorem readSize (g : Gate) (ok : Legal g) :
    (readList g).toFinset.card ≤ 2 ∧
    (g.op = .not → (readList g).toFinset.card ≤ 1) := by
  have h := List.toFinset_card_le (readList g)
  have size := ok.2
  rcases ok.1 with e | e | e <;> simp [readList, e] at * <;> omega

theorem andRel (m : Bool) (a b c d : Bool) :
    R m a c → R m b d → R m (a && b) (c && d) := by
  unfold R
  rintro ⟨ac,h⟩ ⟨bd,g⟩
  constructor
  · simp only [Bool.and_eq_true]
    exact fun e => ⟨ac e.1, bd e.2⟩
  · intro hm
    rw [h hm, g hm]

theorem orRel (m : Bool) (a b c d : Bool) :
    R m a c → R m b d → R m (a || b) (c || d) := by
  unfold R
  rintro ⟨ac,h⟩ ⟨bd,g⟩
  constructor
  · simp only [Bool.or_eq_true]
    exact Or.imp ac bd
  · intro hm
    rw [h hm, g hm]

theorem observeGate (g : Gate) (ok : Legal g) (m : Bool)
    (mode : g.op = .not → m = false) (x y : List Bool)
    (obs : Observes m (readList g).toFinset x y) :
    R m (value g x) (value g y) := by
  rcases g with ⟨op,is⟩
  obtain ⟨types,sz⟩ := ok
  change op = .and ∨ op = .or ∨ op = .not at types
  change op = .not → m = false at mode
  rcases types with rfl | rfl | rfl
  · change ∀ i ∈ is.toFinset, _ at obs
    simp only [value, GateOp.eval]
    clear sz
    induction is with
    | nil => simp [R]
    | cons i is ih =>
      rw [List.map_cons, List.map_cons, List.all_cons, List.all_cons]
      apply andRel
      · exact obs i (by simp)
      · exact ih (fun j hj => obs j (by simp [List.mem_toFinset.mp hj]))
  · change ∀ i ∈ is.toFinset, _ at obs
    simp only [value, GateOp.eval]
    clear sz
    induction is with
    | nil => simp [R]
    | cons i is ih =>
      rw [List.map_cons, List.map_cons, List.any_cons, List.any_cons]
      apply orRel
      · exact obs i (by simp)
      · exact ih (fun j hj => obs j (by simp [List.mem_toFinset.mp hj]))
  · cases is with
    | nil => simp [value, GateOp.eval, R]
    | cons i is =>
      have he := (obs i (by simp [readList])).2 (mode rfl)
      simp only [List.getD_eq_getElem?_getD] at he
      simp [value, GateOp.eval, he, R]

def before (n : ℕ) (g : Gate) (S : Finset ℕ) : Finset ℕ :=
  if n ∈ S then S.erase n ∪ (readList g).toFinset else S

theorem beforeSize {g : Gate} (ok : Legal g) (n : ℕ) (S : Finset ℕ) :
    (before n g S).card ≤ S.card + 1 ∧
    (g.op = .not → (before n g S).card ≤ S.card) := by
  unfold before
  by_cases hn : n ∈ S
  · rw [ite_eq_left hn]
    have h := Finset.card_union_le (S.erase n) (readList g).toFinset
    rw [Finset.card_erase_of_mem hn] at h
    have := Finset.card_pos.mpr ⟨n, hn⟩
    obtain ⟨bound, small⟩ := readSize g ok
    constructor
    · omega
    · intro he
      have := small he
      omega
  · simp [hn]

def step (x : List Bool) (g : Gate) : List Bool := x ++ [value g x]

theorem observeStep {g : Gate} {n : ℕ} {S : Finset ℕ} {m : Bool}
    (ok : Legal g) (mode : g.op = .not → m = false)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (h : Observes m (before n g S) x y) :
    Observes m S (step x g) (step y g) := by
  intro i hi
  by_cases eq : i = n
  · subst i
    have hg := observeGate g ok m mode x y
      (fun j hj => h j (by simp [before, hi, hj]))
    simpa [step, List.getD_eq_getElem?_getD, List.getElem?_append_right, hx, hy] using hg
  have he : i ∈ before n g S := by
    unfold before
    split <;> simp [eq, hi]
  by_cases lt : i < n
  · have ax : i < x.length := by omega
    have ay : i < y.length := by omega
    simp only [step, List.getD_eq_getElem?_getD,
      List.getElem?_append_left ax, List.getElem?_append_left ay]
    simpa only [List.getD_eq_getElem?_getD] using h i he
  · have ax : (step x g).length ≤ i := by simp [step, hx]; omega
    have ay : (step y g).length ≤ i := by simp [step, hy]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ax, List.getElem?_eq_none ay, R]

/-- Pull a set of requested wire indices back through a straight-line program.
    Erasure counts a shared wire once regardless of how often it is used. -/
theorem pull (gs : List Gate) (ok : ∀ g ∈ gs, Legal g) (n : ℕ) (S : Finset ℕ) :
    ∃ T : Finset ℕ, T.card ≤ S.card + gs.length ∧
      (T.card = S.card + gs.length → ∀ g ∈ gs, g.op ≠ .not) ∧
      ∀ m : Bool, (∀ g ∈ gs, g.op = .not → m = false) →
      ∀ x y : List Bool, x.length = n → y.length = n → Observes m T x y →
        Observes m S (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing n with
  | nil => exact ⟨S, by simp, by simp, fun _ _ _ _ _ _ h => h⟩
  | cons g gs ih =>
    have hg := ok g (by simp)
    obtain ⟨U, size, strict, lifts⟩ :=
      ih (fun z hz => ok z (by simp [hz])) (n+1)
    obtain ⟨le,small⟩ := beforeSize hg n U
    refine ⟨before n g U, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]
      intro he z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · intro all
        have := small all
        omega
      · exact strict (by omega) z rest
    · intro m mode x y hx hy h
      rw [List.foldl_cons, List.foldl_cons]
      exact lifts m (fun z hz => mode z (by simp [hz])) (step x g) (step y g)
        (by simp [step, hx]) (by simp [step, hy])
        (observeStep hg (mode g (by simp)) x y hx hy h)

theorem footprint {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : HasCircuitSize n f s) :
    ∃ S : Finset (Fin n), S.card ≤ s+1 ∧
      ∀ x y : Fin n → Bool, (∀ i ∈ S, R (decide (S.card = s+1)) (x i) (y i)) →
      f x = true → f y = true := by
  obtain ⟨C, legal, size, eval⟩ := hf
  have lg (g : Gate) (hg : g ∈ C.gates) : Legal g := by
    obtain ⟨yes, lim⟩ := legal g hg
    exact ⟨by simpa using yes, lim⟩
  obtain ⟨T, cap, rigid, push⟩ := pull C.gates lg n {C.output}
  let S := Finset.univ.filter (fun i : Fin n => i.val ∈ T)
  have st : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ eq
      exact Fin.ext eq
  rw [Finset.card_singleton] at cap rigid
  change C.gates.length ≤ s at size
  refine ⟨S, by omega, ?_⟩
  intro x y h truth
  let m := decide (S.card = s+1)
  have mode (g : Gate) (hg : g ∈ C.gates) (nt : g.op = .not) : m = false := by
    apply decide_eq_false
    intro eq
    exact rigid (by omega) g hg nt
  have inputs : Observes m T (List.ofFn x) (List.ofFn y) := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases valid : i < n
    · rw [dite_eq_left valid, dite_eq_left valid]
      exact h ⟨i,valid⟩ (by simp [S,hi])
    · simp [valid, R]
  have result := push m mode _ _ (List.length_ofFn) (List.length_ofFn)
    inputs C.output (Finset.mem_singleton_self _)
  change R m (C.eval (List.ofFn x)) (C.eval (List.ofFn y)) at result
  rw [eval, eval] at result
  exact result.1 truth

def Covers {n : ℕ} (H : (Fin n → Bool) → Prop) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ n-3 →
    ∀ x : Fin n → Bool, ∃ y, H y ∧ ∀ i ∈ S, y i = x i

def Tops {n : ℕ} (H : (Fin n → Bool) → Prop) : Prop :=
  ∀ (S : Finset (Fin n)), S.card = n-2 → ∃ y, H y ∧ ∀ i ∈ S, y i = true

def Hits {n : ℕ} (H : (Fin n → Bool) → Prop) : Prop :=
  ∀ f, HasCircuitSize n f (n-3) → (∃ x, f x = true) → ∃ y, H y ∧ f y = true

/-- Sufficient test for all circuits. The accompanying proof supplies the converse
    by constructing two elementary families of circuits. -/
theorem hit_of_cover {n : ℕ} (hn : 4 ≤ n) {H : (Fin n → Bool) → Prop}
    (small : Covers H) (top : Tops H) : Hits H := by
  rintro f hf ⟨x, hx⟩
  obtain ⟨S, cap, push⟩ := footprint hf
  by_cases h : S.card ≤ n-3
  · obtain ⟨y, hy, same⟩ := small S h x
    exact ⟨y, hy, push x y (fun i hi => by simp [R, same i hi]) hx⟩
  · obtain ⟨y, hy, allTrue⟩ := top S (by omega)
    have tight : S.card = n-3+1 := by omega
    exact ⟨y, hy, push x y (fun i hi => by simp [R, tight, allTrue i hi]) hx⟩

def wt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

theorem extend_weight {n k : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool)
    (room : k + S.card ≤ n) :
    ∃ y : Fin n → Bool, (∀ i ∈ S, y i = x i) ∧
        wt y = (S.filter fun i => x i = true).card + k := by
  have cap : k ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨U, free, count⟩ := Finset.exists_subset_card_eq cap
  let T := S.filter fun i => x i = true
  have apart : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro i hi hu
    exact (Finset.mem_compl.mp (free hu)) (Finset.mem_filter.mp hi).1
  let y : Fin n → Bool := fun i => decide (i ∈ T ∪ U)
  refine ⟨y, ?_, ?_⟩
  · intro i hi
    have hu : i ∉ U := fun h => (Finset.mem_compl.mp (free h)) hi
    simp [y, hu, T, hi]
  · have eq : (Finset.univ.filter fun i => y i = true) = T ∪ U := by
      ext i
      simp [y]
    unfold wt
    rw [eq, Finset.card_union_of_disjoint apart, count]

/-- Any residue mod four meets every cylinder with at least three free bits. -/
theorem covers_residue {n r : ℕ} (hn : 4 ≤ n) (hr : r < 4) :
    Covers (n := n) (fun x => wt x % 4 = r) := by
  intro S hs x
  let w := (S.filter fun i => x i = true).card
  let k := (r+4-w%4)%4
  have hk : k ≤ 3 := by unfold k; omega
  have he : (w+k)%4 = r := by unfold k; omega
  obtain ⟨y, same, count⟩ := extend_weight (k := k) S x (by omega)
  exact ⟨y, by change wt y % 4 = r; rw [count]; exact he, same⟩

/-- At even n either even residue works. At odd n use n-1 mod four. -/
theorem hits_residue {n r : ℕ} (hn : 4 ≤ n) (hr : r = 0 ∨ r = 2)
    (choice : n % 2 = 0 ∨ (n-1)%4 = r) :
    Hits (n := n) (fun x => wt x % 4 = r) := by
  apply hit_of_cover hn (covers_residue hn (by omega))
  intro S hs
  have pick : ∃ k : ℕ, k ≤ 2 ∧ (S.card+k)%4 = r := by
    by_cases h : S.card % 4 = r
    · exact ⟨0, by omega⟩
    by_cases o : n%2 = 0
    · exact ⟨2, by omega⟩
    exact ⟨1, by omega⟩
  obtain ⟨k, hk, count⟩ := pick
  obtain ⟨y, same, size⟩ :=
    extend_weight (k := k) S (fun _ => true) (by omega)
  simp at size
  exact ⟨y, by change wt y % 4 = r; rw [size]; exact count, same⟩

/-- The single residue given by the largest even weight always suffices. -/
theorem one_class {n : ℕ} (hn : 4 ≤ n) :
    let H : (Fin n → Bool) → Prop := fun x => wt x % 4 = (2 * (n / 2)) % 4
    (∀ x, H x → wt x % 2 = 0) ∧ Hits H := by
  dsimp only
  constructor
  · intro x hx
    omega
  · exact hits_residue hn (by omega) (by omega)

def flip {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ T then !x i else x i

theorem flip_twice {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    flip T (flip T x) = x := by
  funext i
  by_cases h : i ∈ T <;> simp [flip, h]

theorem flip_parity {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    (wt (flip T x) + T.card) % 2 = wt x % 2 := by
  let A := T.filter fun i => x i = true
  let B := T.filter fun i => x i ≠ true
  let C := Tᶜ.filter fun i => x i = true
  have ab : A.card + B.card = T.card := by
    exact Finset.card_filter_add_card_filter_not (s := T) (p := fun i => x i = true)
  have w : wt x = A.card + C.card := by
    have e : (Finset.univ.filter fun i => x i = true) = A ∪ C := by
      ext i
      by_cases h : i ∈ T <;> simp [A, C, h]
    have dis : Disjoint A C := by
      simp only [Finset.disjoint_left, A, C, Finset.mem_filter, Finset.mem_compl]
      exact fun _ h h' => h'.1 h.1
    unfold wt
    rw [e, Finset.card_union_of_disjoint dis]
  have z : wt (flip T x) = B.card + C.card := by
    have e : (Finset.univ.filter fun i => flip T x i = true) = B ∪ C := by
      ext i
      by_cases h : i ∈ T <;> simp [flip, B, C, h]
    have dis : Disjoint B C := by
      simp only [Finset.disjoint_left, B, C, Finset.mem_filter, Finset.mem_compl]
      exact fun _ h h' => h'.1 h.1
    unfold wt
    rw [e, Finset.card_union_of_disjoint dis]
  omega

def almostTop {n : ℕ} (i : Fin n) : Fin n → Bool := fun j => decide (j ≠ i)

/-- The translated residue class plus all but at most one missing top row. -/
def probe {n : ℕ} (T : Finset (Fin n)) (j : Fin n) (x : Fin n → Bool) : Prop :=
  wt (flip T x) % 4 = (n - n%2 - T.card) % 4 ∨
  (n%2 = 1 ∧ ∃ i ∈ T, i ≠ j ∧ x = almostTop i)

theorem translated {n : ℕ} (hn : 4 ≤ n) (T : Finset (Fin n))
    (small : T.card ≤ 3) (j : Fin n) :
    (∀ x, probe T j x → wt x % 2 = 0) ∧ Hits (probe T j) := by
  constructor
  · intro x hx
    rcases hx with h | ⟨odd, i, _, _, rfl⟩
    · have := flip_parity T x
      omega
    · have eq : (Finset.univ.filter fun k => almostTop i k = true) =
          Finset.univ.erase i := by
        ext k
        simp [almostTop]
      unfold wt
      rw [eq, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      omega
  apply hit_of_cover hn
  · intro S size x
    obtain ⟨y, hy, same⟩ := covers_residue (r := (n - n%2 - T.card)%4)
      hn (by omega) S size (flip T x)
    refine ⟨flip T y, .inl ?_, ?_⟩
    · rw [flip_twice]
      exact hy
    · intro i hi
      have e := same i hi
      by_cases mem : i ∈ T <;> simp [flip, e, mem] at *
  · intro S size
    by_cases even : n%2 = 0
    · refine ⟨(fun _ => true), .inl ?_, fun _ _ => rfl⟩
      have eq : (Finset.univ.filter fun k => flip T (fun _ => true) k = true) = Tᶜ := by
        ext k
        simp [flip]
      unfold wt
      rw [eq, Finset.card_compl, Fintype.card_fin, even, Nat.sub_zero]
    have ex : ∃ i ∈ Sᶜ, i ≠ j := by
      by_contra no
      have sub : Sᶜ ⊆ {j} := by
        intro i mem
        exact Finset.mem_singleton.mpr (by by_contra h; exact no ⟨i, mem, h⟩)
      have := Finset.card_le_card sub
      rw [Finset.card_singleton, Finset.card_compl, Fintype.card_fin] at this
      omega
    obtain ⟨i, free, neq⟩ := ex
    refine ⟨almostTop i, ?_, ?_⟩
    · by_cases inside : i ∈ T
      · exact .inr ⟨by omega, i, inside, neq, rfl⟩
      left
      have eq : (Finset.univ.filter fun k => flip T (almostTop i) k = true) =
          Tᶜ.erase i := by
        ext k
        by_cases same : k = i
        · subst k
          simp [flip, almostTop, inside]
        · by_cases mem : k ∈ T <;> simp [flip, almostTop, mem, same]
      unfold wt
      rw [eq, Finset.card_erase_of_mem (Finset.mem_compl.mpr inside),
          Finset.card_compl, Fintype.card_fin]
      omega
    · intro k hk
      have h : k ≠ i := fun e => (Finset.mem_compl.mp free) (e ▸ hk)
      simp [almostTop, h]


/- Exact count for a translated residue. -/
def prepend {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases b x

theorem prepend_succ {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    prepend b x i.succ = x i := by simp [prepend]

theorem prepend_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    prepend b x 0 = b := by simp [prepend]

theorem prep_inj {n : ℕ} {b : Bool} : Function.Injective (@prepend n b) := by
  intro x y he
  funext i
  have hh := congrFun he i.succ
  simpa [prepend_succ] using hh

theorem weight_prepend {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    wt (prepend b x) = wt x + if b then 1 else 0 := by
  let S := (Finset.univ.filter fun i => x i = true).image Fin.succ
  have card : S.card = wt x := Finset.card_image_of_injective _ (Fin.succ_injective n)
  have free : (0 : Fin (n+1)) ∉ S := by simp [S]
  have eq : (Finset.univ.filter fun i => prepend b x i = true) =
      if b then insert 0 S else S := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> simp [prepend_zero, free]
    · cases b <;> simp [prepend_succ, S]
  unfold wt at *
  rw [eq]
  cases b <;> simp [Finset.card_insert_of_notMem free,card]

def layer (n r : ℕ) :=
  Finset.univ.filter fun x : Fin n → Bool => wt x % 4 = r

def N (n r : ℕ) : ℕ := (layer n r).card

theorem step_count (n r : ℕ) (hr : r < 4) :
    N (n+1) r = N n r + N n ((r+3)%4) := by
  have pieces : layer (n+1) r =
      (layer n r).image (prepend false) ∪
      (layer n ((r+3)%4)).image (prepend true) := by
    ext y
    have hu : ∃ b x, y = @prepend n b x := by
      refine ⟨y 0, fun i => y i.succ, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [prepend_zero]
      · rw [prepend_succ]
    obtain ⟨b,x,rfl⟩ := hu
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, weight_prepend]
    constructor
    · intro hy
      cases b
      · exact Or.inl ⟨x, by simpa using hy, rfl⟩
      · simp at hy
        exact Or.inr ⟨x, by omega, rfl⟩
    · rintro (⟨z,hz,h⟩ | ⟨z,hz,h⟩)
      · have hb := congrFun h 0
        simp only [prepend_zero] at hb
        subst b
        have := prep_inj h
        subst z
        simpa
      · have hb := congrFun h 0
        simp only [prepend_zero] at hb
        subst b
        have := prep_inj h
        subst z
        simp
        omega
  have dis : Disjoint ((layer n r).image (prepend false))
      ((layer n ((r+3)%4)).image (prepend true)) := by
    rw [Finset.disjoint_left]
    intro x h g
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b, _, e⟩ := Finset.mem_image.mp g
    have := congrFun e 0
    simp [prepend_zero] at this
  unfold N
  rw [pieces, Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ prep_inj, Finset.card_image_of_injective _ prep_inj]

theorem adjacent (n : ℕ) :
    N (n+1) 0 = N n 0 + N n 3 ∧ N (n+1) 1 = N n 1 + N n 0 ∧
    N (n+1) 2 = N n 2 + N n 1 ∧ N (n+1) 3 = N n 3 + N n 2 :=
  ⟨step_count n 0 (by decide), step_count n 1 (by decide),
   step_count n 2 (by decide), step_count n 3 (by decide)⟩

theorem initial :
    N 0 0 = 1 ∧ N 0 1 = 0 ∧ N 0 2 = 0 ∧ N 0 3 = 0 := by
  simp [N, layer, wt]

theorem balanced (n : ℕ) :
    N (n+1) 0 + N (n+1) 2 = 2^n ∧
    N (n+1) 1 + N (n+1) 3 = 2^n := by
  induction n with
  | zero =>
    have := adjacent 0
    have := initial
    omega
  | succ n ih =>
    have := adjacent (n+1)
    rw [Nat.pow_succ]
    omega

theorem four_more (n r : ℕ) (hn : 1 ≤ n) (hr : r < 4) :
    N (n+4) r + 4*N n r = 5 * 2^n := by
  have bal : 2*(N n 0 + N n 2) = 2^n ∧ 2*(N n 1 + N n 3) = 2^n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [(balanced k).1, (balanced k).2, Nat.pow_succ]
    omega
  have a := adjacent n
  have b := adjacent (n+1)
  have c := adjacent (n+2)
  have d := adjacent (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b c d
  have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rr with rfl | rfl | rfl | rfl <;> omega

theorem eight_more (n r : ℕ) (hn : 1 ≤ n) (hr : r < 4) :
    N (n+8) r = 16*N n r + 60 * 2^n := by
  have a := four_more n r hn hr
  have b := four_more (n+4) r (by omega) hr
  rw [show n+4+4 = n+8 by rfl, Nat.pow_add] at b
  omega

/-- Number of coordinates to complement as a function of n modulo eight. -/
def shiftCount (n : ℕ) : ℕ := [2,1,3,2,0,0,1,0].getD (n%8) 0
def chosen (n : ℕ) : ℕ := (n - n%2 - shiftCount n)%4

theorem shift_ok (n : ℕ) :
    shiftCount n ≤ 3 ∧
    (n%2 = 1 → shiftCount n ≤ 1 + if n%8 = 3 then 1 else 0) := by
  have h : n%8 = 0 ∨ n%8 = 1 ∨ n%8 = 2 ∨ n%8 = 3 ∨
      n%8 = 4 ∨ n%8 = 5 ∨ n%8 = 6 ∨ n%8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
    simp [shiftCount,h] <;> omega

theorem chosen_period (n : ℕ) (hn : 4 ≤ n) : chosen (n+8) = chosen n := by
  have e : shiftCount (n+8) = shiftCount n := by
    unfold shiftCount
    rw [show (n+8)%8 = n%8 by omega]
  have size := (shift_ok n).1
  unfold chosen
  rw [e]
  omega

private def table : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | k+1, r => table k r + table k ((r+3)%4)

private theorem table_eq (n r : ℕ) (hr : r < 4) : N n r = table n r := by
  induction n generalizing r with
  | zero =>
    have := initial
    have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases rr with rfl | rfl | rfl | rfl <;> simp [table] <;> omega
  | succ n ih =>
    rw [step_count n r hr, ih r hr, ih ((r+3)%4) (by omega), table]

set_option maxHeartbeats 600000 in
private theorem starters (n : ℕ) (hn : 4 ≤ n) (small : n < 12) :
    N n (chosen n) + 2^(n/2-1) = 2^(n-2) := by
  rw [table_eq n (chosen n) (by unfold chosen; omega)]
  have values : n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem chosen_size (n : ℕ) (hn : 4 ≤ n) :
    N n (chosen n) + 2^(n/2-1) = 2^(n-2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 12
    · exact starters n hn small
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n-8, by omega⟩
    have hk : 4 ≤ k := by omega
    have old := ih k (by omega) hk
    have pow : 2^k = 2^(k-2) * 4 := by
      conv => lhs; rw [show k = k-2+2 by omega, Nat.pow_add]
    rw [chosen_period k hk, eight_more k _ (by omega) (by unfold chosen; omega)]
    rw [show (k+8)/2-1 = k/2-1+4 by omega, show k+8-2 = k-2+8 by omega,
        Nat.pow_add 2 (k/2-1), Nat.pow_add 2 (k-2)]
    omega

/-- XOR with T is a bijection. Pulling back a layer preserves its size. -/
theorem translated_size {n : ℕ} (T : Finset (Fin n)) (r : ℕ) :
    (Finset.univ.filter fun x => wt (flip T x) % 4 = r).card = N n r := by
  unfold N layer
  apply Finset.card_bij (fun x _ => flip T x)
  · intro x hx
    simpa using hx
  · intro x _ y _ eq
    simpa [flip_twice] using congrArg (flip T) eq
  · intro x hx
    exact ⟨flip T x, by simpa [flip_twice] using hx, flip_twice T x⟩

/-- Explicit finite bound for the actual HasCircuitSize predicate. The extra
    row occurs only at n congruent to three modulo eight. -/
theorem finite_upper (n : ℕ) (hn : 4 ≤ n) :
    ∃ H : Finset (Fin n → Bool),
      (∀ x ∈ H, wt x % 2 = 0) ∧ Hits (fun x => x ∈ H) ∧
      H.card + 2^(n/2-1) ≤ 2^(n-2) + (if n%8 = 3 then 1 else 0) := by
  obtain ⟨cap,odd⟩ := shift_ok n
  have room : shiftCount n ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, _, size⟩ := Finset.exists_subset_card_eq room
  have choice : ∃ j : Fin n, (T.erase j).card = T.card-1 := by
    by_cases h : T.Nonempty
    · obtain ⟨j,hj⟩ := h
      exact ⟨j, Finset.card_erase_of_mem hj⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨⟨0, by omega⟩, by simp⟩
  obtain ⟨j, erase⟩ := choice
  let core := Finset.univ.filter fun x => wt (flip T x) % 4 = chosen n
  let extra := if n%2 = 1 then (T.erase j).image almostTop else ∅
  have eq (x : Fin n → Bool) : x ∈ core ∪ extra ↔ probe T j x := by
    by_cases h : n%2 = 1
    · simp [core, extra, probe, chosen, size, h, Finset.mem_image]
      constructor
      · rintro (a | ⟨i, ⟨ne, mem⟩, e⟩)
        · exact .inl a
        · exact .inr ⟨i,mem,ne,e.symm⟩
      · rintro (a | ⟨i,mem,ne,e⟩)
        · exact .inl a
        · exact .inr ⟨i,⟨ne,mem⟩,e.symm⟩
    · rw [Finset.mem_union, Finset.mem_filter]
      simp [extra, probe, chosen, size, h]
  obtain ⟨even,hits⟩ := translated hn T (by omega) j
  refine ⟨core ∪ extra, fun x h => even x ((eq x).mp h), ?_, ?_⟩
  · intro f hf yes
    obtain ⟨y,hy,t⟩ := hits f hf yes
    exact ⟨y, (eq y).mpr hy, t⟩
  · have c : core.card = N n (chosen n) := translated_size T _
    have e : extra.card ≤ (if n%8 = 3 then 1 else 0) := by
      unfold extra
      split
      next h =>
        have := odd h
        have hp : ((T.erase j).image almostTop).card ≤ (T.erase j).card :=
          Finset.card_image_le
        omega
      · simp
    have := Finset.card_union_le core extra
    have := chosen_size n hn
    omega

end EvenHitting
