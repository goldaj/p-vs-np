/- A precheck lemma, not an OpenGoat submission. -/
namespace Pilot

theorem finiteUniformBudget
    {α : Type} (Good : Nat → α → Prop)
    (mono : ∀ {p q : Nat} {x : α}, p ≤ q → Good p x → Good q x)
    (xs : List α) (each : ∀ x ∈ xs, ∃ p, Good p x) :
    ∃ p, ∀ x ∈ xs, Good p x := by
  induction xs with
  | nil =>
    exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨pa, ha⟩ := each a (by simp)
    obtain ⟨pb, hb⟩ := ih (fun x hx => each x (by simp [hx]))
    refine ⟨max pa pb, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mono (Nat.le_max_left _ _) ha
    · exact mono (Nat.le_max_right _ _) (hb x hx)

theorem noGlobalBudgetYieldsOutsideEveryCoveredList
    {α : Type} (Yes : α → Prop) (Good : Nat → α → Prop)
    (mono : ∀ {p q : Nat} {x : α}, p ≤ q → Good p x → Good q x)
    (xs : List α) (each : ∀ x ∈ xs, ∃ p, Good p x)
    (hard : ∀ p, ∃ x, Yes x ∧ ¬ Good p x) :
    ∀ q, ∃ x, Yes x ∧ ¬ Good q x ∧ x ∉ xs := by
  obtain ⟨p, hp⟩ := finiteUniformBudget Good mono xs each
  intro q
  obtain ⟨x, hYes, hBad⟩ := hard (max p q)
  exact ⟨x, hYes, fun h => hBad (mono (Nat.le_max_right _ _) h),
    fun hx => hBad (mono (Nat.le_max_left _ _) (hp x hx))⟩

def wordsExactly : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsExactly n).map (false :: ·) ++ (wordsExactly n).map (true :: ·)

theorem mem_wordsExactly (x : List Bool) : x ∈ wordsExactly x.length := by
  induction x with
  | nil => simp [wordsExactly]
  | cons b x ih =>
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

def wordsAtMost : Nat → List (List Bool)
  | 0 => wordsExactly 0
  | n + 1 => wordsAtMost n ++ wordsExactly (n + 1)

theorem mem_wordsAtMost (x : List Bool) (n : Nat) (hx : x.length ≤ n) :
    x ∈ wordsAtMost n := by
  induction n with
  | zero =>
    have h : x.length = 0 := Nat.le_zero.mp hx
    simpa [wordsAtMost, h] using mem_wordsExactly x
  | succ n ih =>
    by_cases h : x.length ≤ n
    · exact List.mem_append_left _ (ih h)
    · have h' : x.length = n + 1 := by omega
      exact List.mem_append_right _ (h' ▸ mem_wordsExactly x)

theorem arbitrarilyLongHardWords
    (Yes : List Bool → Prop) (Good : Nat → List Bool → Prop)
    (mono : ∀ {p q : Nat} {x : List Bool}, p ≤ q → Good p x → Good q x)
    (eachYes : ∀ x, Yes x → ∃ p, Good p x)
    (hard : ∀ p, ∃ x, Yes x ∧ ¬ Good p x) :
    ∀ q n, ∃ x, n < x.length ∧ Yes x ∧ ¬ Good q x := by
  classical
  intro q n
  let Cond : Nat → List Bool → Prop := fun p x => Yes x → Good p x
  have condMono : ∀ {p r : Nat} {x : List Bool}, p ≤ r → Cond p x → Cond r x :=
    fun h hp hyes => mono h (hp hyes)
  have condEach : ∀ x ∈ wordsAtMost n, ∃ p, Cond p x := by
    intro x _
    by_cases h : Yes x
    · obtain ⟨p, hp⟩ := eachYes x h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun hyes => False.elim (h hyes)⟩
  have condHard : ∀ p, ∃ x, Yes x ∧ ¬ Cond p x := by
    intro p
    obtain ⟨x, h, hbad⟩ := hard p
    exact ⟨x, h, fun hcond => hbad (hcond h)⟩
  obtain ⟨x, h, hbad, hout⟩ :=
    noGlobalBudgetYieldsOutsideEveryCoveredList Yes Cond condMono
      (wordsAtMost n) condEach condHard q
  exact ⟨x, Nat.lt_of_not_ge (fun hx => hout (mem_wordsAtMost x n hx)), h,
    fun hg => hbad (fun _ => hg)⟩

#print axioms finiteUniformBudget
#print axioms noGlobalBudgetYieldsOutsideEveryCoveredList
#print axioms arbitrarilyLongHardWords

/- A target growth rate q can stay in the bound while removing finitely many
   exceptional words: use the same q plus a nonnegative constant. -/
theorem arbitrarilyLongAboveTargetGrowth
    (Yes : List Bool → Prop) (Good : Nat → List Bool → Prop)
    (mono : ∀ {p r : Nat} {x : List Bool}, p ≤ r → Good p x → Good r x)
    (eachYes : ∀ x, Yes x → ∃ p, Good p x)
    (q : Nat → Nat)
    (hardShift : ∀ c : Nat, ∃ x, Yes x ∧ ¬ Good (q x.length + c) x) :
    ∀ n : Nat, ∃ x, n < x.length ∧ Yes x ∧ ¬ Good (q x.length) x := by
  let G : Nat → List Bool → Prop := fun c x => Good (q x.length + c) x
  have gmono : ∀ {p r : Nat} {x : List Bool}, p ≤ r → G p x → G r x :=
    fun h hp => mono (Nat.add_le_add_left h _) hp
  have geach : ∀ x, Yes x → ∃ c, G c x := by
    intro x h
    obtain ⟨p, hp⟩ := eachYes x h
    exact ⟨p, mono (Nat.le_add_left _ _) hp⟩
  intro n
  obtain ⟨x, hl, hy, hbad⟩ := arbitrarilyLongHardWords Yes G gmono geach hardShift 0 n
  exact ⟨x, hl, hy, by simpa [G] using hbad⟩

#print axioms arbitrarilyLongAboveTargetGrowth
end Pilot
