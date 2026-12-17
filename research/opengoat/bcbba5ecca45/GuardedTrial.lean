import Init

/-!
The local obstruction, and a count for *any* continuation policy
that can reach its target only on tapes avoiding one word per trial.
Bits are measured in the polarity of the displayed literals.
-/
namespace GuardedTrial

/-- k forward clauses, followed by the closing clause. -/
def Cycle (k : Nat) (z a : Nat → Prop) : Prop :=
  (∀ i, i < k → (¬ z i ∨ z (i+1) ∨ a i)) ∧ (¬ z k ∨ ¬ z 0 ∨ a k)

theorem forced (k : Nat) (z a : Nat → Prop) (h : Cycle k z a)
    (miss : ∀ i, i ≤ k → ¬ a i) (root : z 0) :
    ∀ i, i ≤ k → z i := by
  intro i
  induction i with
  | zero => exact fun _ => root
  | succ i ih =>
    intro hi
    rcases h.1 i (by omega) with hn | hp | ha
    · exact False.elim (hn (ih (by omega)))
    · exact hp
    · exact False.elim (miss i (by omega) ha)

theorem close (k : Nat) (z a : Nat → Prop)
    (miss : ∀ i, i ≤ k → ¬ a i) (root : z 0) : ¬ Cycle k z a := by
  intro h
  rcases h.2 with hn | hn | ha
  · exact hn (forced k z a h miss root k (by omega))
  · exact hn root
  · exact miss k (by omega) ha

/-- Enumerate one independent block of random bits per trial. -/
def tapes (w : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range w).flatMap (fun x => (tapes w m).map (x :: ·))

theorem length_blocks (l : List Nat) (t : List (List Nat)) :
    (l.flatMap (fun x => t.map (x :: ·))).length = l.length * t.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem length_tapes (w m : Nat) : (tapes w m).length = w^m := by
  induction m with
  | zero => simp [tapes]
  | succ m ih => rw [tapes, length_blocks, List.length_range, ih,
      Nat.pow_succ, Nat.mul_comm]

/-- Number the closing word last. -/
def good (w : Nat) (xs : List Nat) : Bool := decide (w ∉ xs)

theorem filter_blocks (w : Nat) (l : List Nat) (t : List (List Nat))
    (ok : w ∉ l) :
    (l.flatMap (fun x => t.map (x :: ·))).filter (good w) =
    l.flatMap (fun x => (t.filter (good w)).map (x :: ·)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : w ≠ x := fun e => ok (by simp [e])
    have hs : w ∉ xs := fun h => ok (by simp [h])
    rw [List.flatMap_cons, List.filter_append, ih hs, List.flatMap_cons]
    congr 1
    clear ih
    induction t with
    | nil => rfl
    | cons y ys ih' =>
      by_cases hy : w ∈ y
      · simp [good, hx, hy] at ih' ⊢
        exact ih'
      · simp [good, hx, hy] at ih' ⊢
        exact ih'

theorem last_block (w : Nat) (t : List (List Nat)) :
    (t.map (w :: ·)).filter (good w) = [] := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [good] at ih ⊢

theorem avoid_tapes (w m : Nat) :
    (tapes (w+1) m).filter (good w) = tapes w m := by
  induction m with
  | zero => simp [tapes, good]
  | succ m ih =>
    rw [tapes, List.range_succ, List.flatMap_append, List.filter_append,
        filter_blocks w _ _ (by simp), ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, last_block, List.append_nil, tapes]

theorem upper (w m : Nat) (reach : List Nat → Bool)
    (blocked : ∀ xs, reach xs = true → w ∉ xs) :
    ((tapes (w+1) m).filter reach).length ≤ w^m := by
  have eq : ((tapes (w+1) m).filter (good w)).filter reach =
      (tapes (w+1) m).filter reach := by
    rw [List.filter_filter]
    congr 1
    funext xs
    cases e : reach xs with
    | false => simp
    | true => simp [good, blocked xs e]
  rw [← eq, avoid_tapes, ← length_tapes w m]
  exact List.length_filter_le _ _

end GuardedTrial
