import Lean

/-- Arithmetic certificate only. The hypotheses are established by the
    combinatorial argument, not formalized in this file. -/
theorem strongerCrossingCharge (p q q0 g t x g1 y E : Int)
    (h1 : x + q0 ≤ 3*q)
    (h2 : x ≤ p + g + t)
    (h3 : g + t ≤ p)
    (h4 : E + t ≤ 5*p + 3*q + x + y)
    (h5 : 2*y + x ≤ 3*q)
    (h6 : y + x + g1 ≤ 3*q)
    (h7 : 4*y + 14*g ≤ 16*q0 + 5*g1) :
    193*E + 151*t ≤ 1017*(p + q) := by omega

#print axioms strongerCrossingCharge
