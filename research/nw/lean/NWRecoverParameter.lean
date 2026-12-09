/- Self-authored C3 dimension recovery: the seed, not the table, determines m. -/
namespace Pilot

def seedLength (d m : Nat) : Nat := d * m^2 + d

def recoverParameter (d s : Nat) : Option Nat :=
  (List.range (s+1)).find? (fun m => seedLength d m == s)

theorem seedLengthCoversParameter {d m : Nat} (hd : 0 < d) : m ≤ seedLength d m := by
  have sq : m ≤ m*m := by
    cases m with
    | zero => simp
    | succ k =>
      have h := Nat.mul_le_mul_right (k+1) (Nat.succ_pos k)
      simpa only [Nat.one_mul] using h
  exact Nat.le_trans sq (by
    unfold seedLength
    rw [Nat.pow_two]
    have h := Nat.le_mul_of_pos_left (m*m) hd
    omega)

theorem seedLengthStrictlyIncreasing {d : Nat} (hd : 0 < d) :
    ∀ a b, a < b → seedLength d a < seedLength d b := by
  intro a b hab
  have sq : a*a < b*b := by
    have cap := Nat.mul_le_mul_left a (Nat.le_of_lt hab)
    have h := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < b)
    exact Nat.lt_of_le_of_lt cap h
  simpa only [seedLength, Nat.pow_two] using
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left sq hd) d

theorem recoverParameterExact {d m : Nat} (hd : 0 < d) :
    recoverParameter d (seedLength d m) = some m := by
  have existsIdx : ∃ x ∈ List.range (seedLength d m+1), (seedLength d x == seedLength d m) = true :=
    ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le (seedLengthCoversParameter hd)), by simp⟩
  have present := List.find?_isSome.mpr existsIdx
  unfold recoverParameter
  cases h : (List.range (seedLength d m+1)).find? (fun x => seedLength d x == seedLength d m) with
  | none => rw [h] at present; contradiction
  | some x =>
    have eq := List.find?_some h
    simp only [beq_iff_eq] at eq
    congr 1
    rcases Nat.lt_trichotomy x m with lt | same | gt
    · have hlt := seedLengthStrictlyIncreasing hd x m lt
      omega
    · exact same
    · have hgt := seedLengthStrictlyIncreasing hd m x gt
      omega

theorem recoverParameterSound {d s m : Nat} (h : recoverParameter d s = some m) :
    seedLength d m = s ∧ m ≤ s := by
  unfold recoverParameter at h
  obtain he := List.find?_some h
  have hm := List.mem_range.mp (List.mem_of_find?_eq_some h)
  exact ⟨beq_iff_eq.mp he, by omega⟩

theorem outputBoundForAnyParsedSeed {d s m a : Nat} (h : recoverParameter d s = some m) :
    (m^2)^a+a ≤ (s^2)^a+a := by
  have bound := (recoverParameterSound h).2
  exact Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left bound 2) a) a

#print axioms recoverParameterExact
#print axioms recoverParameterSound
#print axioms outputBoundForAnyParsedSeed
end Pilot
