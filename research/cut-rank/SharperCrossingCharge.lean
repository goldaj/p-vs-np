import Lean

/-- Only the linear implication is formalized; graph counting is separate. -/
theorem sharperCrossingCharge (p q q0 g t x g1 y E z0 : Int)
    (h2 : x ≤ p + g + t)
    (h3 : g + t ≤ p)
    (h4 : E + t ≤ 5*p + 3*q + x + y)
    (h5 : 2*y + x ≤ 3*q)
    (h6 : y + x + g1 ≤ 3*q)
    (h7 : 4*y + 14*g + 4*z0 ≤ 16*q0 + 5*g1)
    (h8 : 4*g + 7*x + 8*y ≤ 21*q + q0 + 4*z0)
    (h9 : x + q0 + 2*z0 ≤ 3*q) :
    1057*E + 799*t ≤ 5553*(p + q) := by omega

#print axioms sharperCrossingCharge
