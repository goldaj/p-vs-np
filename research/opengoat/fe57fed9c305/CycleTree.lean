import Init

/- A query tree for the odd cycle after recovering the oriented variables.
Every terminal read checks one of the original paired triples. -/
namespace OddCycle

structure Inside where
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool

inductive Slot where
  | b | c | d | e | f | g

def readSlot (v : Inside) : Slot → Bool
  | .b => v.b
  | .c => v.c
  | .d => v.d
  | .e => v.e
  | .f => v.f
  | .g => v.g

inductive Line where
  | abz | ade | afg | bdf | beg | cdg | cef

def mono (t x y z : Bool) : Bool := (x == t) && (y == t) && (z == t)

-- A constant triple of colour t falsifies one original clause.
def falsified (a z : Bool) (v : Inside) (t : Bool) : Line → Bool
  | .abz => mono t a v.b z
  | .ade => mono t a v.d v.e
  | .afg => mono t a v.f v.g
  | .bdf => mono t v.b v.d v.f
  | .beg => mono t v.b v.e v.g
  | .cdg => mono t v.c v.d v.g
  | .cef => mono t v.c v.e v.f

inductive LocalTree where
  | leaf (t : Bool) (l : Line)
  | ask (slot : Slot) (test : Bool) (hit miss : LocalTree)

def LocalTree.run (a z : Bool) (v : Inside) : LocalTree → Bool
  | .leaf t l => falsified a z v t l
  | .ask s test hit miss =>
      if readSlot v s = test then hit.run a z v else miss.run a z v

def LocalTree.leaves : LocalTree → Nat
  | .leaf .. => 1
  | .ask _ _ left right => left.leaves + right.leaves

def LocalTree.depth : LocalTree → Nat
  | .leaf .. => 0
  | .ask _ _ left right => max left.depth right.depth + 1

def terminal (t : Bool) : LocalTree :=
  .ask .b t (.leaf t .abz) <|
  .ask .d t
    (.ask .e t (.leaf t .ade) <|
     .ask .g (!t) (.leaf (!t) .beg) <|
     .ask .f t (.leaf t .afg) <|
     .ask .c t (.leaf t .cdg) (.leaf (!t) .cef))
    (.ask .f (!t) (.leaf (!t) .bdf) <|
     .ask .g t (.leaf t .afg) <|
     .ask .e (!t) (.leaf (!t) .beg) <|
     .ask .c (!t) (.leaf (!t) .cdg) (.leaf t .cef))

theorem terminal_ok : ∀ t b c d e f g : Bool,
    (terminal t).run t t ⟨b, c, d, e, f, g⟩ = true := by decide

theorem terminal_size : ∀ t, (terminal t).leaves = 11 ∧ (terminal t).depth = 6 := by
  decide

def expected (u : Bool) (k : Nat) : Bool := if k % 2 = 0 then u else !u

theorem compose (u : Bool) (p q : Nat) :
    expected (expected u p) q = expected u (p + q) := by
  unfold expected
  split <;> split <;> split <;> first | rfl | omega | simp

inductive Tree where
  | finish (i : Nat) (test : Bool)
  | pivot (j : Nat) (expectedValue : Bool) (bad good : Tree)

def Tree.leaves : Tree → Nat
  | .finish _ t => (terminal t).leaves
  | .pivot _ _ l r => l.leaves + r.leaves

def Tree.depth : Tree → Nat
  | .finish _ t => (terminal t).depth
  | .pivot _ _ l r => max l.depth r.depth + 1

def Tree.run (n : Nat) (a : Nat → Bool) (v : Nat → Inside) : Tree → Bool
  | .finish i t => decide (i < n) && (terminal t).run (a i) (a (i+1)) (v i)
  | .pivot j t l r => if a j = t then r.run n a v else l.run n a v

-- Strictly interior pivots keep the queried anchors free along every path.
def Tree.inside (i j : Nat) : Tree → Prop
  | .finish k _ => i = k ∧ j = k + 1
  | .pivot k _ l r => i < k ∧ k < j ∧ l.inside i k ∧ r.inside k j

private theorem other (s t : Bool) (diff : s ≠ t) : s = !t := by
  cases s <;> cases t <;> simp_all

theorem interval (n h i j : Nat) (u v : Bool)
    (hlt : i < j) (hend : j ≤ n) (cap : j - i ≤ 2 ^ h)
    (bad : v ≠ expected u (j - i)) :
    ∃ tr : Tree, tr.inside i j ∧ tr.leaves = 11 * (j - i) ∧ tr.depth ≤ 6 + h ∧
      ∀ (a : Nat → Bool) (x : Nat → Inside), a i = u → a j = v → tr.run n a x = true := by
  induction h using Nat.strongRecOn generalizing i j u v with
  | ind h ih =>
    by_cases single : j = i + 1
    · subst j
      have same : v = u := by
        cases u <;> cases v <;> simp [expected] at bad ⊢
      subst v
      refine ⟨.finish i u, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · simp [Tree.leaves, (terminal_size u).1]
      · simp [Tree.depth, (terminal_size u).2]
      · intro a x ha hb
        have hi : i < n := by omega
        simp only [Tree.run, hi, decide_true, Bool.true_and, ha, hb]
        exact terminal_ok u (x i).b (x i).c (x i).d (x i).e (x i).f (x i).g
    cases h with
    | zero => simp at cap; omega
    | succ h =>
      let k := (i + j) / 2
      have hik : i < k := by unfold k; omega
      have hkj : k < j := by unfold k; omega
      rw [Nat.pow_succ] at cap
      let w := expected u (k - i)
      have right : v ≠ expected w (j - k) := by
        unfold w
        rw [compose, show k - i + (j - k) = j - i by omega]
        exact bad
      obtain ⟨l, il, sl, dl, vl⟩ :=
        ih h (by omega) i k u (!w) hik (by omega) (by unfold k; omega)
          (show (!w) ≠ w by cases w <;> decide)
      obtain ⟨r, ir, sr, dr, vr⟩ :=
        ih h (by omega) k j w v hkj hend (by unfold k; omega) right
      refine ⟨.pivot k w l r, ⟨hik, hkj, il, ir⟩, ?_, ?_, ?_⟩
      · rw [Tree.leaves, sl, sr]
        omega
      · rw [Tree.depth]
        omega
      · intro a x ha hb
        rw [Tree.run]
        split
        · exact vr a x ‹a k = w› hb
        · exact vl a x ha (other _ _ ‹a k ≠ w›)

/-- Identify the last anchor with the first. Each assignment reaches a
falsified input clause, and the complete binary tree has exactly 22n leaves. -/
theorem odd_cycle (n h : Nat) (odd : n % 2 = 1) (cap : n ≤ 2 ^ h) :
    ∃ l r : Tree, l.inside 0 n ∧ r.inside 0 n ∧
      (Tree.pivot 0 true l r).leaves = 22 * n ∧
      (Tree.pivot 0 true l r).depth ≤ 7 + h ∧
      ∀ (a : Nat → Bool) (x : Nat → Inside), a n = a 0 →
        (Tree.pivot 0 true l r).run n a x = true := by
  have pos : 0 < n := by omega
  obtain ⟨l, il, sl, dl, vl⟩ := interval n h 0 n false false pos (by omega)
    (by simpa using cap) (by simp [expected, odd])
  obtain ⟨r, ir, sr, dr, vr⟩ := interval n h 0 n true true pos (by omega)
    (by simpa using cap) (by simp [expected, odd])
  refine ⟨l, r, il, ir, ?_, ?_, ?_⟩
  · rw [Tree.leaves, sl, sr]
    omega
  · rw [Tree.depth]
    omega
  · intro a x close
    cases ha : a 0 with
    | false => simpa [Tree.run, ha] using vl a x ha (close.trans ha)
    | true => simpa [Tree.run, ha] using vr a x ha (close.trans ha)

end OddCycle
