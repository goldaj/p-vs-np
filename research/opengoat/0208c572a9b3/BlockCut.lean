import Init

/- A scan edge is tagged by its scan and its smaller rank (zero based).
   All X rows are ordinary, and all columns meeting X are nonwrapping.
   Only X membership is needed to cover every crossing edge. -/
namespace BlockCut

abbrev Edge := Bool × Nat

def rowHit (a r p : Nat) : Prop := a*r ≤ p ∧ p < a*r + 16*r

def colHit (a r p : Nat) : Prop :=
  ∃ j i, a ≤ i ∧ i < a+16 ∧ i ≤ j ∧ j < i+r ∧
    p + j = j*r + (r-1) + i

def left (a r j : Nat) := j*r + (r-1) + max a (j+1-r) - j
def right (a r j : Nat) := j*r + (r-1) + min (a+15) j - j

theorem interval (a r p : Nat) (hr : 21 ≤ r) :
    colHit a r p ↔ ∃ j, a ≤ j ∧ j < a+r+15 ∧ left a r j ≤ p ∧ p ≤ right a r j := by
  unfold colHit left right
  constructor
  · rintro ⟨j,i,ha,hb,hc,hd,he⟩
    exact ⟨j, by omega, by omega, by omega, by omega⟩
  · rintro ⟨j,ha,hb,hc,hd⟩
    refine ⟨j, p+j-(j*r+(r-1)), ?_⟩
    omega

def crossing (hit : Nat → Prop) (p : Nat) : Prop :=
  (hit p ∧ ¬ hit (p+1)) ∨ (¬ hit p ∧ hit (p+1))

def tags (a r : Nat) : List Edge :=
  (true, a*r-1) :: (true, a*r+16*r-1) ::
  (((List.range (r+15)).map fun d => (false, left a r (a+d)-1)) ++
   ((List.range (r+15)).map fun d => (false, right a r (a+d))))

theorem covers (a r p : Nat) (hr : 21 ≤ r) (row : Bool)
    (h : crossing (if row then rowHit a r else colHit a r) p) :
    (row, p) ∈ tags a r := by
  cases row with
  | true =>
    change crossing (rowHit a r) p at h
    unfold crossing rowHit at h
    have ends : p = a*r-1 ∨ p = a*r+16*r-1 := by omega
    rcases ends with eq | eq <;> simp [tags, eq]
  | false =>
    change crossing (colHit a r) p at h
    simp only [tags, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    rcases h with ⟨inside, outside⟩ | ⟨outside, inside⟩
    · obtain ⟨j,ha,hb,lo,hi⟩ := (interval a r p hr).mp inside
      have eq : right a r j = p := by
        apply Decidable.byContradiction
        intro ne
        exact outside ((interval a r (p+1) hr).mpr ⟨j,ha,hb,by omega,by omega⟩)
      exact Or.inr (Or.inr (Or.inr ⟨j-a, by omega, by rw [show a+(j-a) = j by omega, eq]⟩))
    · obtain ⟨j,ha,hb,lo,hi⟩ := (interval a r (p+1) hr).mp inside
      have eq : left a r j - 1 = p := by
        apply Decidable.byContradiction
        intro ne
        exact outside ((interval a r p hr).mpr ⟨j,ha,hb,by omega,by omega⟩)
      exact Or.inr (Or.inr (Or.inl ⟨j-a, by omega, by rw [show a+(j-a) = j by omega, eq]⟩))

theorem length_le (xs ys : List Edge) (nd : xs.Nodup)
    (inc : ∀ e ∈ xs, e ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := inc _ (by simp)
    have sub : ∀ e ∈ xs, e ∈ ys.erase x := by
      intro e he
      have ne : e ≠ x := fun eq => hx (eq ▸ he)
      exact (List.mem_erase_of_ne ne).mpr (inc e (by simp [he]))
    have small := ih (ys.erase x) hn sub
    have len := List.length_erase_of_mem mem
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

-- One distinct crossing tag per edge-disjoint path would exceed this bound.
theorem cut (a r : Nat) (hr : 21 ≤ r) (edges : List Edge) (nd : edges.Nodup)
    (cross : ∀ e ∈ edges, crossing (if e.1 then rowHit a r else colHit a r) e.2) :
    edges.length ≤ 2*r+32 ∧ edges.length < 4*r-8 := by
  have cap := length_le edges (tags a r) nd (fun e he => covers a r e.2 hr e.1 (cross e he))
  have count : (tags a r).length = 2*r+32 := by
    simp only [tags, List.length_cons, List.length_append, List.length_map, List.length_range]
    omega
  omega

end BlockCut
