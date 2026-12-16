import Init

/- A port reference value is read from model counts of a single block.
   A missing pin is represented by 0. For a pin in 3..7 the parameter t
   is the chosen common port value of the canonical seven-bit word. -/
namespace PortReference

def line (x y z : Bool) : Bool := !((x == y) && (y == z))

def base (a b c d e f g : Bool) : Bool :=
  line a d e && line a f g && line b d f && line b e g &&
  line c d g && line c e f && (a || b || d)

def pin (k : Nat) (t c d e f g : Bool) : Bool :=
  match k with
  | 0 => true
  | 3 => c == t
  | 4 => d == !t
  | 5 => e == !t
  | 6 => f == !t
  | 7 => g == !t
  | _ => false

def both (h : Bool → Nat) := h false + h true

/-- Count models conditioned on the two ports. Summing over the
    pinned coordinate counts a compatible six-bit model exactly once. -/
def models (k : Nat) (t a b : Bool) : Nat :=
  both fun c => both fun d => both fun e => both fun f => both fun g =>
    if pin k t c d e f g && base a b c d e f g then 1 else 0

def counts (k : Nat) (t : Bool) : Nat × Nat × Nat × Nat :=
  (models k t false false, models k t false true,
   models k t true false, models k t true true)

theorem table :
    ([0,3,4,5,6,7].map fun k => (counts k false, counts k true)) =
      [((4,0,0,5),(4,0,0,5)), ((4,0,0,0),(0,0,0,5)),
       ((4,0,0,1),(0,0,0,4)), ((3,0,0,1),(1,0,0,4)),
       ((3,0,0,1),(1,0,0,4)), ((3,0,0,1),(1,0,0,4))] := by
  decide +kernel

/-- A seven-variable family selects its minority. A six-variable
    family selects its majority. -/
def choose (intact : Bool) (n₀ n₁ : Nat) : Bool :=
  if intact then decide (n₁ < n₀) else decide (n₀ < n₁)

theorem select (t : Bool) (k : Nat) (valid : k ∈ [0,3,4,5,6,7]) :
    models k t false true = 0 ∧ models k t true false = 0 ∧
    models k t false false ≠ models k t true true ∧
    choose (k == 0) (models k t false false) (models k t true true) =
      (if k == 0 then false else t) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases t <;> decide +kernel

theorem flip (whole : Bool) (u v : Nat) (different : u ≠ v) :
    choose whole v u = !(choose whole u v) := by
  rcases Nat.lt_or_gt_of_ne different with h | h
  · have g : ¬ v < u := by omega
    cases whole <;> simp [choose,h,g]
  · have g : ¬ u < v := by omega
    cases whole <;> simp [choose,h,g]

/-- Evaluating the vertex relation at the transported reference tuple
    gives the same residual bit even under independent port flips. -/
def residual (charge a b c : Bool) := charge ^^ a ^^ b ^^ c

theorem transport (q a b c x y z : Bool) :
    residual (q ^^ x ^^ y ^^ z) (a ^^ x) (b ^^ y) (c ^^ z) = residual q a b c := by
  cases q <;> cases a <;> cases b <;> cases c <;>
    cases x <;> cases y <;> cases z <;> rfl

/-- In a sum over any selected vertices, the two ends of an internal
    removed edge cancel, while exactly one selected end contributes t. -/
def incidence (inside t : Bool) := inside && t

theorem boundary (insideLeft insideRight t : Bool) :
    (incidence insideLeft t ^^ incidence insideRight t) =
       incidence (insideLeft ^^ insideRight) t := by
  cases insideLeft <;> cases insideRight <;> cases t <;> rfl

end PortReference
