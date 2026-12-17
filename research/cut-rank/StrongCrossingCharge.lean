import Lean

namespace CrossingCharge

theorem certificate
    (p q q0 g t x g1 E : Int)
    (h1 : x + q0 ≤ 3*q)
    (h2 : x ≤ p + g + t)
    (h3 : g + t ≤ p)
    (h4 : 2*g ≤ 2*q0 + g1)
    (h5 : 2*E + 2*t ≤ 10*p + 9*q + x)
    (h6 : E + t + g1 ≤ 5*p + 6*q) :
    29*E + 23*t ≤ 153*(p+q) := by
  omega

theorem rankTwenty (E t : Int) (ht : 0 ≤ t)
    (hc : 29*E + 23*t ≤ 153*20) : E ≤ 105 := by
  omega

#print axioms certificate
#print axioms rankTwenty
end CrossingCharge
