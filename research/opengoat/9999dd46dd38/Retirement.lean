/- The local invariant behind the earliest-tip algorithm.
   The proof uses only Lean's prelude. Vertices are indexed by their
   topological ranks. The type of indices can include any number of routes. -/

namespace ReservedPath

variable {I : Type} [DecidableEq I]

def visit (tip : I → Option Nat) (past : I → Nat → Prop) (i : I) (x : Nat) : Prop :=
  past i x ∨ tip i = some x

structure Safe (apart : I → I → Prop) (tip : I → Option Nat)
    (past : I → Nat → Prop) : Prop where
  disjoint : ∀ i j, apart i j → ∀ x, visit tip past i x → visit tip past j x → False
  behind : ∀ i j, apart i j → ∀ x y, past i x → tip j = some y → x < y

def replaceTip (tip : I → Option Nat) (i : I) (dest : Option Nat) (j : I) :=
  if j = i then dest else tip j

def record (past : I → Nat → Prop) (i : I) (v : Nat) (j : I) (x : Nat) : Prop :=
  past j x ∨ j = i ∧ x = v

theorem step_safe (apart : I → I → Prop)
    (symm : ∀ i j, apart i j → apart j i)
    (irrefl : ∀ i, ¬ apart i i)
    (tip : I → Option Nat) (past : I → Nat → Prop) (ok : Safe apart tip past)
    (i : I) (v : Nat) (dest : Option Nat)
    (current : tip i = some v)
    (first : ∀ j y, tip j = some y → v ≤ y)
    (forward : ∀ x, dest = some x → v < x)
    (clear : ∀ j, apart i j → ∀ x, dest = some x → tip j ≠ some x) :
    Safe apart (replaceTip tip i dest) (record past i v) := by
  have classify : ∀ j x, visit (replaceTip tip i dest) (record past i v) j x →
      visit tip past j x ∨ (j = i ∧ dest = some x) := by
    intro j x h
    rcases h with (hp | ⟨rfl, rfl⟩) | ht
    · exact .inl (.inl hp)
    · exact .inl (.inr current)
    · by_cases eq : j = i
      · exact .inr ⟨eq, by simpa [replaceTip, eq] using ht⟩
      · exact .inl (.inr (by simpa [replaceTip, eq] using ht))
  have fresh : ∀ j, apart i j → ∀ x, dest = some x → visit tip past j x → False := by
    intro j hij x hx h
    rcases h with hp | ht
    · exact Nat.lt_asymm (forward x hx) (ok.behind j i (symm i j hij) x v hp current)
    · exact clear j hij x hx ht
  constructor
  · intro j k hjk x hj hk
    rcases classify j x hj with oldj | ⟨eqj, hx⟩
    · rcases classify k x hk with oldk | ⟨eqk, hx⟩
      · exact ok.disjoint j k hjk x oldj oldk
      · subst k
        exact fresh j (symm j i hjk) x hx oldj
    · subst j
      rcases classify k x hk with oldk | ⟨eqk, _⟩
      · exact fresh k hjk x hx oldk
      · subst k
        exact irrefl i hjk
  · intro j k hjk x y hp ht
    by_cases eqk : k = i
    · subst k
      have hv : v < y := forward y (by simpa [replaceTip] using ht)
      rcases hp with old | ⟨eqj, _⟩
      · exact Nat.lt_trans (ok.behind j i hjk x v old current) hv
      · subst j
        exact (irrefl i hjk).elim
    · have stay : tip k = some y := by simpa [replaceTip, eqk] using ht
      rcases hp with old | ⟨eqj, eqx⟩
      · exact ok.behind j k hjk x y old stay
      · subst j
        subst x
        apply Nat.lt_of_le_of_ne (first k y stay)
        intro h
        subst y
        exact ok.disjoint i k hjk v (.inr current) (.inr stay)

end ReservedPath
