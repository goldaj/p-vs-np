import Init

/- A finite verification of the private pins in the decorated construction.
   The host graph, decoding and placement argument are in LowerBound.md. -/
namespace BoundaryVote

def nae (x y z : Bool) : Bool := (x || y || z) && (!x || !y || !z)

def ok (a b c d e f g : Bool) : Bool :=
  nae a d e && nae a f g && nae b d f && nae b e g &&
  nae c d g && nae c e f && (a || b || d)

def hit (x y : Bool) : Nat := if x = y then 1 else 0

def agreements (t a b c d e f g : Bool) :=
  hit a t + hit b t + hit c t + hit d (!t) + hit e (!t) +
  hit f (!t) + hit g (!t)

theorem canonical : ∀ t : Bool, ok t t t (!t) (!t) (!t) (!t) = true := by
  decide

theorem classify : ∀ a b c d e f g : Bool,
    ok a b c d e f g = true ↔
      b = a ∧ c = a ∧ (a = true ∨ d = true) ∧
      hit a d + hit a e + hit a f + hit a g ≤ 1 := by
  decide

-- Even if the first two queried positions are both private, two matching
-- coordinates force every port value in every satisfying extension.
theorem two_pins : ∀ t a b c d e f g : Bool,
    ok a b c d e f g = true → 2 ≤ agreements t a b c d e f g →
    a = t ∧ b = t ∧ c = t := by
  decide

def both (f : Bool → Nat) : Nat := f false + f true

-- Reduction from six free bits to three uses classify to substitute b=c=a
-- and the one private pin supplied by the problem.
def atFour (t a : Bool) : Nat :=
  both fun e => both fun f => both fun g =>
    if ok a a a (!t) e f g then 1 else 0

def atFive (t a : Bool) : Nat :=
  both fun d => both fun f => both fun g =>
    if ok a a a d (!t) f g then 1 else 0

def atSix (t a : Bool) : Nat :=
  both fun d => both fun e => both fun g =>
    if ok a a a d e (!t) g then 1 else 0

def atSeven (t a : Bool) : Nat :=
  both fun d => both fun e => both fun f =>
    if ok a a a d e f (!t) then 1 else 0

theorem four :
    atFour false false = 4 ∧ atFour false true = 1 ∧
    atFour true false = 0 ∧ atFour true true = 4 := by decide

theorem other_counts : ∀ t a : Bool,
    atFive t a = (if t then (if a then 4 else 1) else (if a then 1 else 3)) ∧
    atSix t a = atFive t a ∧ atSeven t a = atFive t a := by
  decide

theorem selected_majority : ∀ t : Bool,
    atFour t (!t) < atFour t t ∧ atFive t (!t) < atFive t t ∧
    atSix t (!t) < atSix t t ∧ atSeven t (!t) < atSeven t t := by
  decide

-- The choice of a strict majority commutes with complementing a tip.
def wins (counts : Bool → Nat) (x : Bool) : Prop := counts (!x) < counts x

theorem sign_transport (counts : Bool → Nat) (x : Bool) :
    wins (fun b => counts (!b)) (!x) ↔ wins counts x := by
  simp [wins]

end BoundaryVote
