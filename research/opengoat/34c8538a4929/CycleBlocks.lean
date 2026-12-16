import Init

/- Boolean checks for the seven-bit trace. A unit chain is encoded by
   implications from the literals of the surviving binary clauses.
   The graph induction and replay of the full CNF are separate. -/
namespace CycleBlocks

def mixed (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

theorem flip_mixed (a b c : Bool) :
    mixed (!a) (!b) (!c) ↔ mixed a b c := by
  simp [mixed]

theorem equal_extension (a : Bool) :
    mixed a (!a) (!a) := by
  cases a <;> simp [mixed]

-- For ports 0,1 the four binary clauses are 45, 67, -4 -6 and -5 -7.
-- Substituting either value of bit 4 gives explicit chains.
def pins01 (d e f g : Bool) : Prop :=
  (d = true ∨ e = true) ∧ (f = true ∨ g = true) ∧
  (d = false ∨ f = false) ∧ (e = false ∨ g = false)

theorem chains (d e f g : Bool) (h : pins01 d e f g) :
    g = d ∧ e = !d ∧ f = !d := by
  obtain ⟨de, fg, df, eg⟩ := h
  cases d with
  | false =>
    have he := de.resolve_left (by decide)
    have hg := eg.resolve_left (by simp [he])
    have hf := fg.resolve_right (by simp [hg])
    exact ⟨hg, he, hf⟩
  | true =>
    have hf := df.resolve_left (by decide)
    have hg := fg.resolve_left (by simp [hf])
    have he := eg.resolve_right (by simp [hg])
    exact ⟨hg, he, hf⟩

theorem closing_units (c d e f g : Bool) (h : pins01 d e f g) :
    (mixed c d g ↔ c = !d) ∧ (mixed c e f ↔ c = d) := by
  obtain ⟨hg, he, hf⟩ := chains d e f g h
  rw [hg, he, hf]
  cases c <;> cases d <;> simp [mixed]

-- A path endpoint toggles its residual charge, an interior vertex does not.
theorem one_flip (x rest b : Bool) :
    ((!x) ^^ rest) = (!b) ↔ (x ^^ rest) = b := by
  cases x <;> cases rest <;> cases b <;> decide

theorem two_flips (x y rest : Bool) :
    ((!x) ^^ (!y) ^^ rest) = (x ^^ y ^^ rest) := by
  cases x <;> cases y <;> cases rest <;> decide

theorem equal_pins_cancel (x y a : Bool) :
    ((x ^^ a) ^^ (y ^^ a)) = (x ^^ y) := by
  cases x <;> cases y <;> cases a <;> decide

theorem final_edge (x y : Bool) (odd : x ^^ y = true) : x ≠ y := by
  cases x <;> cases y <;> simp_all

-- p counts leaf removals with a queried mate. The last edge has no free port.
inductive Cost : Nat → Nat → Nat → Nat → Prop
  | last : Cost 0 0 1 0
  | leaf {p q b s} : Cost p q b s → Cost (p+1) q (b+2) s
  | cycle {p q b s} : Cost p q b s → Cost p (q+1) (b+5) (s+1)

theorem count {p q b s : Nat} (t : Cost p q b s) :
    b = 5*q + 2*p + 1 ∧ s = q := by
  induction t with
  | last => decide
  | leaf _ ih => omega
  | cycle _ ih => omega

end CycleBlocks
