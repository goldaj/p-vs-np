import Init

/- A sharpened version of the displacement argument for OpenGoat 709283727c45.
   Use ordinary integer representatives on the lift of the cyclic index set.
   Neither periodicity nor injectivity is needed once the two edge laws hold. -/
namespace RingOrientation

private theorem transport {m a b : Int} (h : m ∣ a) (e : a = b) : m ∣ b := e ▸ h

private theorem small {m z : Int} (hm : 6 < m)
    (lo : -6 ≤ z) (hi : z ≤ 6) (hz : m ∣ z) : z = 0 := by
  by_cases hp : 0 < z
  · have := Int.le_of_dvd hp hz
    omega
  by_cases hn : z < 0
  · have := Int.le_of_dvd (show 0 < -z by omega) (Int.dvd_neg.mpr hz)
    omega
  omega

/-- At every modulus above six the two edge laws force uniform orientation.
    A negative orientation forces the modulus to divide 21. -/
theorem classify (m : Int) (hm : 6 < m) (D s : Nat → Int)
    (bit : ∀ i, s i = 0 ∨ s i = 1)
    (up : ∀ i, m ∣ D (i+3) - D i + 6 * s i)
    (down : ∀ i, m ∣ D i - D (i+2) + 3 * s (i+2)) :
    (∀ i, s i = 0 ∧ m ∣ D i - D 0) ∨
    ((∀ i, s i = 1) ∧ m ∣ 21) := by
  -- Start at i+2, and use +3 and -2 in the two possible orders.
  have commute (i : Nat) : s i = s (i+2) ∧ s i = s (i+5) := by
    have div : m ∣ 3 * (s (i+2) + s (i+5) - 2 * s i) := by
      have h := Int.dvd_sub (Int.dvd_add (up (i+2)) (down (i+3)))
                            (Int.dvd_add (down i) (up i))
      rw [show i+2+3 = i+5 by rfl, show i+3+2 = i+5 by rfl] at h
      exact transport h (by omega)
    have a := bit i
    have b := bit (i+2)
    have c := bit (i+5)
    have := small hm (by omega) (by omega) div
    omega
  have uniform (i : Nat) : s i = s 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      calc
        s (i+1) = s (i+3) := (commute (i+1)).1
        _ = s (i+5) := (commute (i+3)).1
        _ = s i := (commute i).2.symm
        _ = s 0 := ih
  -- The two steps together move by one place.
  have step (i : Nat) : m ∣ D (i+1) - D i + 9 * s 0 := by
    have h := Int.dvd_add (up i) (down (i+1))
    rw [show i+1+2 = i+3 by rfl, uniform i, uniform (i+3)] at h
    exact transport h (by omega)
  rcases bit 0 with pos | neg
  · left
    intro i
    refine ⟨(uniform i).trans pos, ?_⟩
    induction i with
    | zero => rw [Int.sub_self]; exact Int.dvd_zero _
    | succ i ih =>
      have d := Int.dvd_add (step i) ih
      exact transport d (by omega)
  · right
    refine ⟨fun i => (uniform i).trans neg, ?_⟩
    have h := Int.dvd_sub (Int.dvd_add (Int.dvd_add (step 0) (step 1)) (step 2)) (up 0)
    rw [show 0+1 = (1 : Nat) by rfl, show 1+1 = (2 : Nat) by rfl,
        show 2+1 = (3 : Nat) by rfl] at h
    exact transport h (by omega)

theorem exceptional (m : Int) (hm : 13 ≤ m) (div : m ∣ 21) : m = 21 := by
  have h := Int.le_of_dvd (by decide : (0 : Int) < 21) div
  by_cases he : m = 21
  · exact he
  have := Int.le_of_dvd (show 0 < 21 - m by omega)
    (Int.dvd_sub div (Int.dvd_refl m))
  omega

/-- The lift of φ(i) = 3 - 8i modulo 21 satisfies both negative laws. -/
theorem witness :
    let D : Nat → Int := fun i => 3 - 9 * (i : Int)
    (∀ i, (21 : Int) ∣ D (i+3) - D i + 6) ∧
    (∀ i, (21 : Int) ∣ D i - D (i+2) + 3) := by
  dsimp
  constructor
  · intro i
    exact transport (Int.dvd_neg.mpr (Int.dvd_refl 21)) (by omega)
  · intro i
    exact transport (Int.dvd_refl 21) (by omega)

end RingOrientation
