import Init

/- A depth-first traversal with mutable cache, arbitrary choices of fresh
   selector and first sign at each visited node, and arbitrary evictions.
   'limit' is the minimum support of a prefix, 23*n for the ring family. -/
namespace SelectorCache

abbrev Word := Nat → Option Bool
def Ext (x y : Word) : Prop := ∀ j b, x j = some b → y j = some b
def assign (x : Word) (i : Nat) (b : Bool) : Word :=
  fun j => if j = i then some b else x j

theorem trans {x y z : Word} (xy : Ext x y) (yz : Ext y z) : Ext x z :=
  fun j b h => yz j b (xy j b h)

theorem extendsFresh {x : Word} {i : Nat} (free : x i = none) (b : Bool) :
    Ext x (assign x i b) := by
  intro j c hj
  by_cases h : j = i
  · subst j
    rw [free] at hj
    contradiction
  · simpa [assign, h] using hj

theorem apart {x y : Word} {i : Nat} {b : Bool}
    (l : Ext (assign x i b) y) (r : Ext (assign x i (!b)) y) : False := by
  have a := l i b (by simp [assign])
  have d := r i (!b) (by simp [assign])
  cases b <;> simp_all

inductive Entry
  | key : Word → Entry
  | deep : Nat → Entry

abbrev Cache := Entry → Prop

-- Conservatively exclude all possible future keys under x.
def possible (limit : Nat) (x : Word) : Entry → Prop
  | .key y => Ext x y
  | .deep s => limit ≤ s

def localWrite (limit : Nat) (x : Word) : Entry → Prop
  | .key y => Ext x y
  | .deep s => s < limit

def Fresh (limit : Nat) (x : Word) (c : Cache) : Prop :=
  ∀ e, c e → ¬ possible limit x e

theorem inheritFresh {k : Nat} {x y : Word} {c : Cache}
    (ok : Fresh k x c) (xy : Ext x y) : Fresh k y c := by
  intro e he hp
  apply ok e he
  cases e with
  | key _ => exact trans xy hp
  | deep _ => exact hp

theorem weakenWrite {k : Nat} {x y : Word} {e : Entry}
    (xy : Ext x y) (w : localWrite k y e) : localWrite k x e := by
  cases e with
  | key _ => exact trans xy w
  | deep _ => exact w

/-- Only selector prefixes count as visits. The endpoint permits arbitrary
    further work, writing its own key and smaller residuals. The second call
    receives the actual cache returned by the first call. -/
inductive Run (k : Nat) : Nat → Word → Cache → Cache → Nat → Prop
  | hit {r x c} (seen : ∃ e, c e ∧ possible k x e) : Run k r x c c 1
  | endpoint {x c d}
      (writes : ∀ e, d e → c e ∨ e = .key x ∨ ∃ s, e = .deep s ∧ s < k) :
      Run k 0 x c d 1
  | fork {r x c d f i b a z} {out : Cache}
      (free : x i = none)
      (left : Run k r (assign x i b) c d a)
      (right : Run k r (assign x i (!b)) d f z)
      (retained : ∀ e, out e → e = .key x ∨ f e) :
      Run k (r+1) x c out (1+a+z)

/-- A returned entry was present on input, describes an extension of the
    current word, or has support below the threshold. -/
theorem writes {k r x c d a} (run : Run k r x c d a) :
    ∀ e, d e → c e ∨ localWrite k x e := by
  induction run with
  | hit _ => exact fun _ h => .inl h
  | @endpoint x c d w =>
    intro e he
    rcases w e he with old | rfl | ⟨s, rfl, hs⟩
    · exact .inl old
    · exact .inr (fun _ _ h => h)
    · exact .inr hs
  | @fork r x c d f i b a z out free l p retained ihl ihr =>
    intro e he
    rcases retained e he with rfl | h
    · exact .inr (fun _ _ u => u)
    rcases ihr e h with earlier | hr
    · rcases ihl e earlier with old | hl
      · exact .inl old
      · exact .inr (weakenWrite (extendsFresh free b) hl)
    · exact .inr (weakenWrite (extendsFresh free (!b)) hr)

theorem count {k r x c d a} (run : Run k r x c d a) :
    Fresh k x c → a + 1 = 2^(r+1) := by
  induction run with
  | hit seen =>
    intro clean
    obtain ⟨e, he, hp⟩ := seen
    exact (clean e he hp).elim
  | endpoint _ => intro _; rfl
  | @fork r x c d f i b a z out free l p retained ihl ihr =>
    intro clean
    have first := ihl (inheritFresh clean (extendsFresh free b))
    have second : Fresh k (assign x i (!b)) d := by
      intro e he hp
      rcases writes l e he with old | new
      · exact inheritFresh clean (extendsFresh free (!b)) e old hp
      cases e with
      | key _ => exact apart new hp
      | deep s =>
        change s < k at new
        change k ≤ s at hp
        omega
    have last := ihr second
    rw [Nat.pow_succ 2 (r+1)]
    omega

theorem empty {k n x d a} (run : Run k n x (fun _ => False) d a) :
    a = 2^(n+1) - 1 := by
  have := count run (fun _ h => h.elim)
  omega

end SelectorCache
