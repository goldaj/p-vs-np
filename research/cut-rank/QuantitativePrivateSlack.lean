import Lean

/-- Arithmetic only: the incidences and isolation premises are not formalized. -/
theorem quantitativePrivateSlack
    (p q q0 g g1 t x a d b kp ks s pmax r : Int)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hkp : 0 ≤ kp) (hks : 0 ≤ ks)
    (hs : s = a + 2*d + b + kp + ks)
    (hq0 : q0 ≤ 2*a + 2*d + b + kp)
    (hg1 : g1 ≤ a + 2*d + b + kp)
    (hisolate : q - q0 ≤ g1 + 2*ks)
    (hx : x = 3*q - 2*a - 2*d - b - kp)
    (hgood : 2*g - g1 ≤ 2*q0)
    (ht : t ≤ ks) (hpriv : x ≤ p + g + t)
    (hs' : s = pmax - p) (hr : r = p + q) :
    q ≤ 3*s ∧ p ≤ 9*pmax - 6*r := by
  constructor <;> omega

#print axioms quantitativePrivateSlack
