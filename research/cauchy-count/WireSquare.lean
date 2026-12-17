import Std

theorem squareBound (r t W : Int) :
    4*r*t*(W-r*t) ≤ W*W := by
  let a := W-2*r*t
  have hn : 0 ≤ a*a := by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a := by omega
      have hh := Int.mul_nonneg h' h'
      simpa only [Int.neg_mul_neg] using hh
  have e : a*a = W*W - 4*r*t*(W-r*t) := by
    dsimp [a]
    grind
  omega

theorem constantFactor (r t W s : Int) (hr : 0 ≤ r)
    (tail : 4*s ≤ t*(W-r*t)) : 16*r*s ≤ W*W := by
  have h := Int.mul_le_mul_of_nonneg_left tail (show 0 ≤ 4*r by omega)
  have he : 4*r*(4*s)=16*r*s := by grind
  rw [he] at h
  exact Int.le_trans h (by simpa only [Int.mul_assoc] using squareBound r t W)


theorem rectangleWireBound (a b t : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : a+b ≤ t) : 4*a*b ≤ t*(a+b) := by
  have sq := squareBound 1 a (a+b)
  have he : 4*1*a*((a+b)-1*a) = 4*a*b := by grind
  rw [he] at sq
  exact Int.le_trans sq (Int.mul_le_mul_of_nonneg_right ht (by omega))

def tailArea : List (Int × Int) → Int
  | [] => 0
  | (a,b)::ws => a*b + tailArea ws
def tailWire : List (Int × Int) → Int
  | [] => 0
  | (a,b)::ws => a+b + tailWire ws

theorem tailPacking (t : Int) (ws : List (Int × Int))
    (h : ∀ p ∈ ws, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ t) :
    4*tailArea ws ≤ t*tailWire ws := by
  induction ws with
  | nil => simp [tailArea, tailWire]
  | cons p ws ih =>
    rcases p with ⟨a,b⟩
    have hab := h (a,b) (by simp)
    have hh := rectangleWireBound a b t hab.1 hab.2.1 hab.2.2
    have hw := ih (fun q hq => h q (by simp [hq]))
    simp only [Int.mul_add, Int.mul_assoc] at hh
    simp [tailArea, tailWire, Int.mul_add]
    omega

theorem wireTail (r t W : Int) (ws : List (Int × Int))
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hbudget : tailWire ws ≤ W-r*t)
    (h : ∀ p ∈ ws, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ t) :
    16*r*tailArea ws ≤ W*W := by
  apply constantFactor r t W (tailArea ws) hr
  exact Int.le_trans (tailPacking t ws h) (Int.mul_le_mul_of_nonneg_left hbudget ht)

#print axioms squareBound
#print axioms constantFactor
#print axioms wireTail

