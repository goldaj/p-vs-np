import Init

/- A triple on an ordered stream of signed slots. Membership in J
   selects indices of the stream, allowing exact duplicates. The
   predicate U is the set of vertices available before peeling. -/
namespace PureTransfer

variable {V A : Type}
abbrev Slots (V A : Type) := A → Fin 3 → V × Bool

def Stable (f : Slots V A) (J : A → Prop) (X : V → Prop) : Prop :=
  ∀ v, X v → ∀ b : Bool, ∃ a i, J a ∧ f a i = (v,b) ∧ ∀ j, X (f a j).1

def core (f : Slots V A) (J : A → Prop) (U : V → Prop) (v : V) : Prop :=
  ∃ X, (∀ w, X w → U w) ∧ Stable f J X ∧ X v

variable {f : Slots V A} {J K : A → Prop} {U W : V → Prop}

theorem stable_core (f : Slots V A) (J : A → Prop) (U : V → Prop) :
    Stable f J (core f J U) := by
  rintro v ⟨X,hx,hs,hv⟩ b
  obtain ⟨a,i,ha,hi,rest⟩ := hs v hv b
  exact ⟨a,i,ha,hi,fun j => ⟨X,hx,hs,rest j⟩⟩

theorem contained {v : V} (h : core f J U v) : U v := by
  obtain ⟨X,hx,_,hv⟩ := h
  exact hx _ hv

theorem greatest {X : V → Prop} (hu : ∀ w, X w → U w) (hs : Stable f J X) :
    ∀ v, X v → core f J U v :=
  fun _ hv => ⟨X,hu,hs,hv⟩

theorem monotone (hj : ∀ a, J a → K a) (hu : ∀ w, U w → W w) :
    ∀ v, core f J U v → core f K W v := by
  rintro v ⟨X,hx,hs,hv⟩
  refine ⟨X,fun w h => hu w (hx w h),?_,hv⟩
  intro u h b
  obtain ⟨a,i,ha,hi,rest⟩ := hs _ h b
  exact ⟨a,i,hj a ha,hi,rest⟩

/-- An induced restriction and a second peel have the same outcome
    as imposing both availability predicates before the first peel. -/
theorem delete_after (f : Slots V A) (J : A → Prop) (U W : V → Prop) (v : V) :
    core f J (fun w => core f J U w ∧ W w) v ↔
      core f J (fun w => U w ∧ W w) v := by
  constructor
  · exact monotone (fun _ h => h) (fun _ h => ⟨contained h.1,h.2⟩) v
  · rintro ⟨X,hx,hs,hv⟩
    have old := greatest (U := U) (fun w h => (hx w h).1) hs
    exact ⟨X,fun w h => ⟨old w h,(hx w h).2⟩,hs,hv⟩

/-- Including another copy of a clause never changes the stable sets.
    More generally a matching original index may be reused arbitrarily. -/
theorem support_only {B : Type} (g : Slots V B) (H : B → Prop)
    (same : ∀ a, J a → ∃ b, H b ∧ f a = g b) :
    ∀ v, core f J U v → core g H U v := by
  rintro v ⟨X,hx,hs,hv⟩
  refine ⟨X,hx,?_,hv⟩
  intro w h t
  obtain ⟨a,i,ha,hi,hrest⟩ := hs w h t
  obtain ⟨b,hb,he⟩ := same a ha
  exact ⟨b,i,hb,by rw [← he,hi],by rw [← he]; exact hrest⟩

/-- A common independent sequence at three different prefix lengths. -/
theorem sandwich (g : Slots V Nat) (U : V → Prop) {l r m : Nat}
    (h : l ≤ m) (k : m ≤ r) (v : V) :
    (core g (fun i => i < l) U v → core g (fun i => i < m) U v) ∧
    (core g (fun i => i < m) U v → core g (fun i => i < r) U v) := by
  exact ⟨monotone (fun _ hi => Nat.lt_of_lt_of_le hi h) (fun _ a => a) v,
    monotone (fun _ hi => Nat.lt_of_lt_of_le hi k) (fun _ a => a) v⟩

end PureTransfer
