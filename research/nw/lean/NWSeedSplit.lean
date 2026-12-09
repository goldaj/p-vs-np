/- Exact partition of seed coordinates in the NW hybrid step. -/
namespace Pilot

def splitMasked : List Bool → List Bool → List Bool × List Bool
  | b :: ms, x :: xs =>
    let p := splitMasked ms xs
    if b then (x :: p.1, p.2) else (p.1, x :: p.2)
  | _, _ => ([], [])

def joinMasked : List Bool → List Bool → List Bool → List Bool
  | [], _, _ => []
  | true :: ms, x :: xs, ys => x :: joinMasked ms xs ys
  | false :: ms, xs, y :: ys => y :: joinMasked ms xs ys
  | _, _, _ => []

def marked (mask : List Bool) : Nat := mask.countP id
def unmarked (mask : List Bool) : Nat := mask.countP Bool.not

theorem markedPlusUnmarked (mask : List Bool) :
    marked mask + unmarked mask = mask.length := by
  induction mask with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [marked, unmarked] at * <;> omega

theorem splitMaskedLengths (mask seed : List Bool) (h : seed.length = mask.length) :
    (splitMasked mask seed).1.length = marked mask ∧
    (splitMasked mask seed).2.length = unmarked mask := by
  induction mask generalizing seed with
  | nil => simp [splitMasked, marked, unmarked]
  | cons b bs ih =>
    cases seed with
    | nil => simp at h
    | cons x xs =>
      have htail : xs.length = bs.length := by simpa using h
      obtain ⟨hl, hr⟩ := ih xs htail
      cases b <;> simp [splitMasked, marked, unmarked] at * <;> simp [hl, hr]

theorem joinSplitMasked (mask seed : List Bool) (h : seed.length = mask.length) :
    joinMasked mask (splitMasked mask seed).1 (splitMasked mask seed).2 = seed := by
  induction mask generalizing seed with
  | nil => simp [joinMasked, List.length_eq_zero_iff.mp h]
  | cons b bs ih =>
    cases seed with
    | nil => simp at h
    | cons x xs =>
      have htail : xs.length = bs.length := by simpa using h
      cases b <;> simp [splitMasked, joinMasked, ih xs htail]

theorem splitJoinMasked (mask left right : List Bool)
    (hL : left.length = marked mask) (hR : right.length = unmarked mask) :
    splitMasked mask (joinMasked mask left right) = (left, right) ∧
      (joinMasked mask left right).length = mask.length := by
  induction mask generalizing left right with
  | nil =>
    have hl0 : left = [] := List.length_eq_zero_iff.mp hL
    have hr0 : right = [] := List.length_eq_zero_iff.mp hR
    simp [hl0, hr0, joinMasked, splitMasked]
  | cons b bs ih =>
    cases b with
    | false =>
      cases right with
      | nil => simp [unmarked] at hR
      | cons x xs =>
        have hl : left.length = marked bs := by simpa [marked] using hL
        have hr : xs.length = unmarked bs := by simpa [unmarked] using hR
        have prev := ih left xs hl hr
        simp [joinMasked, splitMasked, prev.1, prev.2]
    | true =>
      cases left with
      | nil => simp [marked] at hL
      | cons x xs =>
        have hl : xs.length = marked bs := by simpa [marked] using hL
        have hr : right.length = unmarked bs := by simpa [unmarked] using hR
        have prev := ih xs right hl hr
        simp [joinMasked, splitMasked, prev.1, prev.2]

theorem spaceSizeFactors (mask : List Bool) :
    2 ^ mask.length = (2 ^ marked mask) * (2 ^ unmarked mask) := by
  rw [← Nat.pow_add, markedPlusUnmarked]

/- For any exact-length enumeration, transporting a test along the inverse
   keeps the count. No independence or approximation assumption is used. -/
theorem countPreservedUnderSplit (mask : List Bool) (ss : List (List Bool))
    (h : ∀ s ∈ ss, s.length = mask.length) (p : List Bool → Bool) :
    (ss.map (splitMasked mask)).countP (fun ab => p (joinMasked mask ab.1 ab.2)) =
      ss.countP p := by
  rw [List.countP_map]
  apply List.countP_congr
  intro s hs
  simp [joinSplitMasked mask s (h s hs)]

#print axioms splitMaskedLengths
#print axioms joinSplitMasked
#print axioms splitJoinMasked
#print axioms spaceSizeFactors
#print axioms countPreservedUnderSplit

theorem nodupMapOn {α β : Type} (ls : List α) (f : α → β)
    (h : ls.Nodup) (inj : ∀ a ∈ ls, ∀ b ∈ ls, f a = f b → a = b) :
    (ls.map f).Nodup := by
  induction ls with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    change (f a :: xs.map f).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2 (fun b hb c hc => inj b (List.mem_cons_of_mem _ hb)
      c (List.mem_cons_of_mem _ hc))⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have e : b = a := inj b (List.mem_cons_of_mem _ hb) a (by simp) he
    exact h.1 (e ▸ hb)

def cartesian {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem memCartesian {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p ∈ cartesian xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  constructor
  · intro h
    obtain ⟨x, hx, hx'⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx'
    subst p
    exact ⟨hx, hy⟩
  · intro ⟨hx, hy⟩
    exact List.mem_flatMap.mpr ⟨p.1, hx, List.mem_map.mpr ⟨p.2, hy, rfl⟩⟩

theorem cartesianNodup {α β : Type} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) : (cartesian xs ys).Nodup := by
  induction xs with
  | nil => simp [cartesian]
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    change (ys.map (fun y => (x,y)) ++ cartesian xs ys).Nodup
    rw [List.nodup_append]
    refine ⟨nodupMapOn ys (fun y => (x,y)) hy
      (fun a _ b _ he => congrArg Prod.snd he), ih hx.2, ?_⟩
    intro ab abmem cm cmem eq
    obtain ⟨y, _, ey⟩ := List.mem_map.mp abmem
    subst ab
    subst cm
    exact hx.1 ((memCartesian xs ys (x,y)).1 cmem).1

theorem maskedFactorization (mask : List Bool) (whole inside outside : List (List Bool))
    (hw : whole.Nodup) (hi : inside.Nodup) (ho : outside.Nodup)
    (eW : ∀ x, x ∈ whole ↔ x.length = mask.length)
    (eI : ∀ x, x ∈ inside ↔ x.length = marked mask)
    (eO : ∀ x, x ∈ outside ↔ x.length = unmarked mask) :
    List.Perm (whole.map (splitMasked mask)) (cartesian inside outside) := by
  have nodup : (whole.map (splitMasked mask)).Nodup := nodupMapOn whole
    (splitMasked mask) hw (by
      intro a ha b hb he
      have ea := joinSplitMasked mask a ((eW a).1 ha)
      have eb := joinSplitMasked mask b ((eW b).1 hb)
      rw [he, eb] at ea
      exact ea.symm)
  apply (List.perm_ext_iff_of_nodup nodup (cartesianNodup inside outside hi ho)).2
  intro p
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    subst p
    obtain ⟨hl, hr⟩ := splitMaskedLengths mask x ((eW x).1 hx)
    exact (memCartesian inside outside _).2 ⟨(eI _).2 hl, (eO _).2 hr⟩
  · intro h
    obtain ⟨hl, hr⟩ := (memCartesian inside outside p).1 h
    have sh := splitJoinMasked mask p.1 p.2 ((eI _).1 hl) ((eO _).1 hr)
    exact List.mem_map.mpr ⟨joinMasked mask p.1 p.2, (eW _).2 sh.2, sh.1⟩

theorem countEqualsIndependentChoices
    (mask : List Bool) (whole inside outside : List (List Bool)) (f : List Bool → Bool)
    (hw : whole.Nodup) (hi : inside.Nodup) (ho : outside.Nodup)
    (eW : ∀ x, x ∈ whole ↔ x.length = mask.length)
    (eI : ∀ x, x ∈ inside ↔ x.length = marked mask)
    (eO : ∀ x, x ∈ outside ↔ x.length = unmarked mask) :
    (cartesian inside outside).countP (fun p => f (joinMasked mask p.1 p.2)) =
      whole.countP f := by
  have perm := maskedFactorization mask whole inside outside hw hi ho eW eI eO
  rw [← perm.countP_eq]
  exact countPreservedUnderSplit mask whole (fun x hx => (eW x).1 hx) f

#print axioms maskedFactorization
#print axioms countEqualsIndependentChoices

def allSeeds : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allSeeds n).map (false :: ·) ++ (allSeeds n).map (true :: ·)

theorem memAllSeeds (x : List Bool) (n : Nat) :
    x ∈ allSeeds n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [allSeeds, List.length_eq_zero_iff]
  | succ n ih =>
    cases x with
    | nil => simp [allSeeds]
    | cons b xs =>
      cases b <;> simp [allSeeds, ih]

theorem allSeedsNodup (n : Nat) : (allSeeds n).Nodup := by
  induction n with
  | zero => simp [allSeeds]
  | succ n ih =>
    rw [allSeeds, List.nodup_append]
    refine ⟨nodupMapOn _ _ ih (fun a _ b _ he => (List.cons.inj he).2),
      nodupMapOn _ _ ih (fun a _ b _ he => (List.cons.inj he).2), ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true (List.cons.inj hxy).1

theorem allSeedsLength (n : Nat) : (allSeeds n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allSeeds, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem fullUniformCountByMask (mask : List Bool) (test : List Bool → Bool) :
    (cartesian (allSeeds (marked mask)) (allSeeds (unmarked mask))).countP
      (fun p => test (joinMasked mask p.1 p.2)) =
    (allSeeds mask.length).countP test := by
  apply countEqualsIndependentChoices
  · exact allSeedsNodup _
  · exact allSeedsNodup _
  · exact allSeedsNodup _
  · intro x; exact memAllSeeds x _
  · intro x; exact memAllSeeds x _
  · intro x; exact memAllSeeds x _

#print axioms allSeedsNodup
#print axioms allSeedsLength
#print axioms fullUniformCountByMask

def seedFromIndex (n i : Nat) : List Bool :=
  (List.range n).map (fun b => Nat.testBit i b)

theorem indexSeedLength (n i : Nat) : (seedFromIndex n i).length = n := by
  simp [seedFromIndex]

theorem indexSeedInjective (n i j : Nat) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : seedFromIndex n i = seedFromIndex n j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < n
  · have hbL : b < (seedFromIndex n i).length := by simpa [indexSeedLength]
    have hbR : b < (seedFromIndex n j).length := by simpa [indexSeedLength]
    have he := congrArg (fun l : List Bool => l[b]?) h
    simpa [seedFromIndex, hb] using he
  · have pow : 2 ^ n ≤ 2 ^ b :=
       Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi pow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj pow)]

def numericSeeds (n : Nat) : List (List Bool) :=
  (List.range (2 ^ n)).map (seedFromIndex n)

theorem numericSeedsPerm (n : Nat) : List.Perm (numericSeeds n) (allSeeds n) := by
  let ns := numericSeeds n
  have hn : ns.Nodup := by
    apply nodupMapOn (List.range (2 ^ n)) (seedFromIndex n) List.nodup_range
    intro a ha b hb haeq
    exact indexSeedInjective n a b (List.mem_range.mp ha) (List.mem_range.mp hb) haeq
  have len : ns.length = (allSeeds n).length := by
    simp [ns, numericSeeds, allSeedsLength]
  have sub : ∀ a ∈ ns, a ∈ allSeeds n := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (memAllSeeds _ _).2 (indexSeedLength n i)
  apply (List.perm_ext_iff_of_nodup hn (allSeedsNodup n)).2
  intro a
  refine ⟨sub a, ?_⟩
  intro hx
  by_cases inNum : a ∈ ns
  · exact inNum
  · have nodup : (a :: ns).Nodup := List.nodup_cons.mpr ⟨inNum, hn⟩
    have le := nodup.length_le_of_subset (fun x hx' => by
      rcases List.mem_cons.mp hx' with rfl | hh
      · exact hx
      · exact sub x hh)
    simp only [List.length_cons] at le
    omega

theorem countForNumericHubSeeds (mask : List Bool) (test : List Bool → Bool) :
    (cartesian (allSeeds (marked mask)) (allSeeds (unmarked mask))).countP
      (fun p => test (joinMasked mask p.1 p.2)) =
    (numericSeeds mask.length).countP test := by
  rw [fullUniformCountByMask, (numericSeedsPerm mask.length).countP_eq]

#print axioms indexSeedInjective
#print axioms numericSeedsPerm
#print axioms countForNumericHubSeeds
end Pilot
