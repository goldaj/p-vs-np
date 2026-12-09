import Std.Tactic

namespace PvsNP
namespace CirculantRails

def next (n i : Nat) : Nat := if i+1 < n then i+1 else 0
def prev (n i : Nat) : Nat := if i=0 then n-1 else i-1
def odd (i : Nat) : Bool := i % 2 == 1

abbrev Vertex := Bool × Nat

def toRail (n : Nat) (v : Vertex) : Vertex :=
  let column := if v.1 then prev n v.2 else v.2
  (Bool.xor v.1 (odd column), column)

def fromRail (n : Nat) (v : Vertex) : Vertex :=
  let side := Bool.xor v.1 (odd v.2)
  (side, if side then next n v.2 else v.2)

theorem next_bound (n i : Nat) (hn : 0 < n) :
    next n i < n := by
  unfold next
  split <;> omega

theorem prev_bound (n i : Nat) (hi : i < n) :
    prev n i < n := by
  unfold prev
  split <;> omega

theorem prev_next (n i : Nat) (hi : i < n) :
    prev n (next n i) = i := by
  unfold next
  split <;> simp [prev] <;> omega

theorem next_prev (n i : Nat) (hi : i < n) :
    next n (prev n i) = i := by
  by_cases h : i = 0
  · have hb : ¬ (n-1)+1 < n := by omega
    simp [prev, h, next, hb]
  · have hb : (i-1)+1 < n := by omega
    simp [prev, h, next, hb]
    omega

theorem next_odd (n i : Nat) (he : n % 2 = 0) (hi : i < n) :
    odd (next n i) = !odd i := by
  by_cases h : i+1 < n
  · by_cases hp : i % 2 = 0
    · have hq : (i+1) % 2 = 1 := by omega
      simp [next, h, odd, hp, hq]
    · have hp' : i % 2 = 1 := by omega
      have hq : (i+1) % 2 = 0 := by omega
      simp [next, h, odd, hp', hq]
  · have hp' : i % 2 = 1 := by omega
    simp [next, h, odd, hp']

theorem prev_odd (n i : Nat) (he : n % 2 = 0) (hi : i < n) :
    odd (prev n i) = !odd i := by
  have h := next_odd n (prev n i) he (prev_bound n i hi)
  rw [next_prev n i hi] at h
  generalize odd i = a at *
  generalize odd (prev n i) = b at *
  cases a <;> cases b <;> simp_all

theorem doubleXor (b c : Bool) : Bool.xor (Bool.xor b c) c = b := by
  cases b <;> cases c <;> rfl

theorem from_to (n : Nat) (v : Vertex) (hv : v.2 < n) :
    fromRail n (toRail n v) = v := by
  rcases v with ⟨b,i⟩
  cases b <;> simp [toRail, fromRail, doubleXor, next_prev n i hv]

theorem to_from (n : Nat) (v : Vertex) (hv : v.2 < n) :
    toRail n (fromRail n v) = v := by
  rcases v with ⟨b,i⟩
  by_cases hb : Bool.xor b (odd i) = true
  · have hc : Bool.xor true (odd i) = b := by rw [← hb, doubleXor]
    simp [toRail, fromRail, hb, prev_next n i hv, hc]
  · have hb' : Bool.xor b (odd i) = false := Bool.eq_false_iff.mpr hb
    have hc : Bool.xor false (odd i) = b := by rw [← hb', doubleXor]
    simp [toRail, fromRail, hb', hc]

theorem to_bound (n : Nat) (v : Vertex) (hv : v.2 < n) :
    (toRail n v).2 < n := by
  rcases v with ⟨b,i⟩
  cases b <;> simp [toRail, hv, prev_bound n i hv]

theorem from_bound (n : Nat) (v : Vertex) (hv : v.2 < n) :
    (fromRail n v).2 < n := by
  have hn : 0 < n := by omega
  by_cases h : Bool.xor v.1 (odd v.2) = true
  · simp [fromRail, h, next_bound n v.2 hn]
  · simp [fromRail, h, hv]

/-- Images of original L_i and its three neighbors R_i, R_(i+1), R_(i+2);
the last two subscripts use cyclic successor, including the seam. -/
theorem edgeImages (n i : Nat) (he : n % 2 = 0) (hi : i < n) :
    toRail n (false, i) = (odd i, i) ∧
    toRail n (true, i) = (odd i, prev n i) ∧
    toRail n (true, next n i) = (!odd i, i) ∧
    toRail n (true, next n (next n i)) = (odd i, next n i) := by
  have hn : 0 < n := by omega
  have hnext := next_bound n i hn
  simp [toRail, prev_odd n i he hi, next_odd n i he hi,
    prev_next n i hi, prev_next n (next n i) hnext]

theorem neq_not (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Every forward rail edge is an image of an original edge, allowing
the opposite orientation for an undirected edge. -/
theorem railStepCovered (n i : Nat) (he : n % 2 = 0) (hi : i < n) (r : Bool) :
    (toRail n (false,i) = (r,i) ∧
      toRail n (true,next n (next n i)) = (r,next n i)) ∨
    (toRail n (false,next n i) = (r,next n i) ∧
      toRail n (true,next n i) = (r,i)) := by
  obtain ⟨hl, _, _, hright⟩ := edgeImages n i he hi
  by_cases h : r = odd i
  · subst r
    exact Or.inl ⟨hl, hright⟩
  · have hn : 0 < n := by omega
    obtain ⟨hleft, hprev, _, _⟩ := edgeImages n (next n i) he (next_bound n i hn)
    have hr : r = odd (next n i) := by
      rw [next_odd n i he hi]
      exact neq_not r (odd i) h
    subst r
    rw [prev_next n i hi] at hprev
    exact Or.inr ⟨hleft, hprev⟩

theorem rungCovered (n i : Nat) (he : n % 2 = 0) (hi : i < n) :
    (toRail n (false,i) = (false,i) ∧ toRail n (true,next n i) = (true,i)) ∨
    (toRail n (false,i) = (true,i) ∧ toRail n (true,next n i) = (false,i)) := by
  obtain ⟨hl, _, hr, _⟩ := edgeImages n i he hi
  cases h : odd i
  · exact Or.inl ⟨by simpa [h] using hl, by simpa [h] using hr⟩
  · exact Or.inr ⟨by simpa [h] using hl, by simpa [h] using hr⟩

/-- The same alternating assignment fails across the odd seam of length 5. -/
theorem oddSeamExample : odd (next 5 4) = odd 4 := by rfl

#print axioms rungCovered
#print axioms railStepCovered
#print axioms edgeImages
#print axioms from_to
#print axioms to_from
#print axioms to_bound
#print axioms from_bound
#print axioms oddSeamExample
end PvsNP.CirculantRails
