import Lean

/-- Arithmetic only. The graph estimates are hypotheses. -/
theorem cleanEdgeSlackArithmetic
    (p q q0 g g1 t x a d b kp ks s pmax r : Int)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hkp : 0 ≤ kp) (hks : 0 ≤ ks)
    (hs : s = a + 2*d + b + kp + ks)
    (hq0 : q0 ≤ 2*a + 2*d + b + kp)
    (hg1 : g1 ≤ a + 2*d + b + kp)
    (hclean : 4*a + 14*g ≤ 16*q0 + 5*g1)
    (hx : x = 3*q - 2*a - 2*d - b - kp)
    (ht : t ≤ ks) (hpriv : x ≤ p + g + t)
    (hs' : s = pmax - p) (hr : r = p + q) :
    14*(3*q-p) ≤ 61*s ∧ 5*p ≤ 61*pmax - 42*r := by
  constructor <;> omega

#print axioms cleanEdgeSlackArithmetic
