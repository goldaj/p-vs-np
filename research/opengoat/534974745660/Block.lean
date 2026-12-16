import Init

/- Semantic checks for one decorated edge block. Variables a and b are
the two ports. The free variables after setting a are b,c,d,e,f,g. -/
namespace DecoratedBlock

def nae (x y z : Bool) : Bool := (x || y || z) && (!x || !y || !z)

def original (a b c d e f g : Bool) : Bool :=
  nae a d e && nae a f g && nae b d f && nae b e g &&
  nae c d g && nae c e f && (a || b || d)

def atZero (b c d e f g : Bool) : Bool :=
  (d || e) && (f || g) && (b || d) && (!b || !d || !f) &&
  nae b e g && nae c d g && nae c e f

def atOne (b c d e f g : Bool) : Bool :=
  (!d || !e) && (!f || !g) && nae b d f &&
  nae b e g && nae c d g && nae c e f

theorem simplification_keeps_each_word : ∀ a b c d e f g : Bool,
    original a b c d e f g = (if a then atOne else atZero) b c d e f g := by
  decide

def repeats (a x : Bool) : Nat := if x = a then 1 else 0

theorem classify : ∀ a b c d e f g : Bool,
    original a b c d e f g = true ↔
      b = a ∧ c = a ∧ (a = true ∨ d = true) ∧
      repeats a d + repeats a e + repeats a f + repeats a g ≤ 1 := by
  decide

def both (f : Bool → Nat) : Nat := f false + f true

def extensions (a : Bool) : Nat :=
  both fun b => both fun c => both fun d =>
  both fun e => both fun f => both fun g =>
    if original a b c d e f g then 1 else 0

theorem different_counts : extensions false = 4 ∧ extensions true = 5 := by
  decide

end DecoratedBlock
