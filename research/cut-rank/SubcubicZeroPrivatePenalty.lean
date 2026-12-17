import Lean

/-- Arithmetic only: the hypotheses come from the separate graph charge. -/
theorem subcubicZeroPrivatePenalty (p q q0 g t x y E z0 : Int)
    (mixed : x ≤ p + g + t)
    (charge : E + t ≤ 5*p + 3*q + x + y)
    (highSlots : x + 2*y ≤ 3*q)
    (clean : 4*g + 7*x + 8*y ≤ 21*q + q0 - 2*z0)
    (missing : x + q0 + 2*z0 ≤ 3*q) :
    4*E + 3*t + z0 ≤ 21*(p + q) := by omega

#print axioms subcubicZeroPrivatePenalty
